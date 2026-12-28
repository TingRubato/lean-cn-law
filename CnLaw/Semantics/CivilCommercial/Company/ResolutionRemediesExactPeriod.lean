import CnLaw.Semantics.CivilCommercial.Company.GeneralProvisions
import CnLaw.Semantics.CivilCommercial.Company.ResolutionRemedies
import CnLaw.Kernel.StatutoryHolidayCalendar

/-! 公司法第 26 条第 2 款。限已确认未被通知参加股东会的股东，仅核验请求期限。 -/
namespace CnLaw.Semantics.CompanyLaw.ResolutionRemedies

open CnLaw CnLaw.TimePeriod
open CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.GeneralProvisions

/-- 只为比较 filed 提供上界。未过原末日时无需查日历，此时返回值不代表最终顺延日。 -/
@[legal_auxiliary "纯日期比较，给定跨度、顺延策略与日历，不判定请求效力"]
def comparisonEnd (s : DaySchedule) (policy : HolidayPolicy) (start filed : Ymd)
    (span : PeriodSpec) : TimeOutcome Ymd :=
  match computePeriodEnd start span .excludeStartDay .noRollover s with
  | .unknown why => .unknown why
  | .determined raw =>
    if filed.toOrdinal ≤ raw.toOrdinal then .determined raw
    else computePeriodEnd start span .excludeStartDay policy s

/-- 可传入 StatutoryHolidayCalendar.classify。两处末日是否顺延分别由调用方指定。 -/
@[legal_model] def omittedCalendarTiming :
    LegalModel (DaySchedule → HolidayPolicy → HolidayPolicy →
      Ymd → Option Ymd → Ymd → TimeOutcome Timing) :=
  art26ResolutionRevocable.withExpected
    (fun s annual discovery r known f =>
      if !r.valid || !f.valid || !(known.all Ymd.valid) then .unknown .invalidDate
      else if f.toOrdinal < r.toOrdinal then .determined .inconsistent
      else
        let year := comparisonEnd s annual r f (.years 1)
        match known with
        | none => year.map fun y => timing (.omitted none) r.toOrdinal f.toOrdinal y.toOrdinal 0
        | some k =>
          if k.toOrdinal < r.toOrdinal ∨ f.toOrdinal < k.toOrdinal then .determined .inconsistent
          else
            match year, comparisonEnd s discovery k f (.days 60) with
            | .determined y, .determined d =>
              .determined (timing (.omitted (some k.toOrdinal)) r.toOrdinal f.toOrdinal
                y.toOrdinal (d.toOrdinal - (k.toOrdinal + 60)))
            | .determined y, .unknown why =>
              if y.toOrdinal < f.toOrdinal then .determined .expired else .unknown why
            | .unknown why, .determined d =>
              if d.toOrdinal < f.toOrdinal then .determined .expired else .unknown why
            | .unknown why, .unknown _ => .unknown why)
    (conclusion := "未被通知参加股东会的股东，自知道或应当知道决议作出之日起六十日内请求撤销，且受决议作出之日起一年的限制。")
    (scopeNote := "仅核对日期。知悉日待证时仍检查一年上限。两项顺延口径与假期安排由外部提供，不判定撤销事由或日内截止时刻。")

variable {s : DaySchedule} {a b : HolidayPolicy} {r k f y d : Ymd}

theorem comparisonEnd_raw {span : PeriodSpec}
    (h : computePeriodEnd r span .excludeStartDay .noRollover s = .determined y)
    (hf : f.toOrdinal ≤ y.toOrdinal) :
    comparisonEnd s a r f span = .determined y := by
  simp [comparisonEnd, h, hf]

theorem comparisonEnd_late {span : PeriodSpec}
    (h : computePeriodEnd r span .excludeStartDay .noRollover s = .determined y)
    (hf : y.toOrdinal < f.toOrdinal) :
    comparisonEnd s a r f span = computePeriodEnd r span .excludeStartDay a s := by
  simp [comparisonEnd, h, Nat.not_le.mpr hf]

theorem omittedCalendar_invalid {known : Option Ymd}
    (h : r.valid = false ∨ f.valid = false ∨ known.all Ymd.valid = false) :
    omittedCalendarTiming.expected s a b r known f = .unknown .invalidDate := by
  rcases h with h | h | h <;> simp [omittedCalendarTiming, LegalModel.withExpected, h]

theorem omittedCalendar_order (hr : r.valid) (hk : k.valid) (hf : f.valid)
    (h : k.toOrdinal < r.toOrdinal ∨ f.toOrdinal < k.toOrdinal) :
    omittedCalendarTiming.expected s a b r (some k) f = .determined .inconsistent := by
  simp [omittedCalendarTiming, LegalModel.withExpected, hr, hk, hf, h]

theorem omittedCalendar_missing (hr : r.valid) (hf : f.valid) (h : r.toOrdinal ≤ f.toOrdinal)
    (hy : comparisonEnd s a r f (.years 1) = .determined y) (hp : r.toOrdinal < y.toOrdinal) :
    omittedCalendarTiming.expected s a b r none f =
      .determined (if y.toOrdinal < f.toOrdinal then .expired else .needsEvidence) := by
  simp [omittedCalendarTiming, LegalModel.withExpected, hr, hf, Nat.not_lt.mpr h, hy,
    TimeOutcome.map, missing_knowledge _ _ _ _ h hp]

theorem omittedCalendar_known (hr : r.valid) (hk : k.valid) (hf : f.valid)
    (h : r.toOrdinal ≤ k.toOrdinal) (h' : k.toOrdinal ≤ f.toOrdinal)
    (hy : comparisonEnd s a r f (.years 1) = .determined y)
    (hd : comparisonEnd s b k f (.days 60) = .determined d)
    (hp : r.toOrdinal < y.toOrdinal) (hs : k.toOrdinal + 60 ≤ d.toOrdinal) :
    omittedCalendarTiming.expected s a b r (some k) f =
      .determined (if f.toOrdinal ≤ y.toOrdinal ∧ f.toOrdinal ≤ d.toOrdinal
        then .timely else .expired) := by
  simp [omittedCalendarTiming, LegalModel.withExpected, hr, hk, hf, hy, hd, timing,
    Nat.not_lt.mpr h, Nat.not_lt.mpr h', Nat.not_lt.mpr (Nat.le_trans h h'),
    Nat.not_le.mpr hp, Nat.add_sub_of_le hs, Nat.le_min, and_comm]

end CnLaw.Semantics.CompanyLaw.ResolutionRemedies
