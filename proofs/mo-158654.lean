import OMAStatements.S_mo_158654
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set OMA.S_mo_158654

noncomputable def box (a b c : ℝ) : ℝ → ℝ :=
  (Ioo a b).indicator fun _ => c

theorem box_int (a b c : ℝ) : (∫ t, box a b c t) = max 0 (b - a) * c := by
  rw [box, integral_indicator_const _ measurableSet_Ioo, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal', smul_eq_mul, max_comm]

theorem box_mem {a b c x : ℝ} (h : x ∈ Ioo a b) : box a b c x = c :=
  indicator_of_mem h _

theorem box_notMem {a b c x : ℝ} (h : x ∉ Ioo a b) : box a b c x = 0 :=
  indicator_of_notMem h _

theorem box_integrable (a b c : ℝ) : Integrable (box a b c) := by
  rw [box, integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const (by simp [Real.volume_Ioo])

theorem box_nonneg {a b c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    0 ≤ box a b c x := by
  by_cases h : x ∈ Ioo a b <;> simp [box, h, hc]

theorem box_outside {a b c x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hx : x ∉ Icc (0 : ℝ) 1) : box a b c x = 0 := by
  apply indicator_of_notMem
  exact fun ⟨h₁, h₂⟩ => hx ⟨ha.trans h₁.le, h₂.le.trans hb⟩

noncomputable def tent (x : ℝ) : ℝ :=
  2 * max 0 (min (2 * (1 - x)) (2 * (x - 1 / 2)))

theorem tent_outside {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) : tent x = 0 := by
  unfold tent
  rw [max_eq_left]
  · ring
  by_cases h : x < 0
  · exact (min_le_right _ _).trans (by linarith)
  · have hx' : 1 < x := lt_of_not_ge (fun hx' => hx ⟨le_of_not_gt h, hx'⟩)
    exact (min_le_left _ _).trans (by linarith)

theorem tent_nonneg (x : ℝ) : 0 ≤ tent x :=
  mul_nonneg (by norm_num) (le_max_left _ _)

theorem tent_integrable : Integrable tent :=
  (show Continuous tent by unfold tent; fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun _ hx => tent_outside hx)

theorem tent_int_pos : 0 < ∫ x, tent x := by
  rw [integral_pos_iff_support_of_nonneg tent_nonneg tent_integrable]
  have hs : Ioo (1 / 2 : ℝ) 1 ⊆ Function.support tent := by
    intro x hx
    have h : 0 < min (2 * (1 - x)) (2 * (x - 1 / 2)) :=
      lt_min (by linarith [hx.2]) (by linarith [hx.1])
    exact ne_of_gt (mul_pos (by norm_num) (h.trans_le (le_max_right _ _)))
  have hv : 0 < volume (Ioo (1 / 2 : ℝ) 1) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    norm_num
  exact hv.trans_le (measure_mono hs)

theorem response {f : ℝ → ℝ} (hzero : ∀ y ≤ 0, f y = 0)
    (hone : ∀ y ∈ Ioo (1 / 2 : ℝ) 1, f y = 1)
    (hout : ∀ y ≥ 1, f y = 0) (c : ℝ) :
    Satisfies (1 / 2) c (fun x => c * tent x) f (box (1 / 2) 1 2) := by
  intro x
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  simp only [div_eq_mul_inv]
  norm_num
  change (∫ t in (0 : ℝ)..min ((1 - x) * 2) (x * 2),
    c * f (x + 1 / 2 * t) * box (1 / 2) 1 2 (x - 1 / 2 * t)) = c * tent x
  set z := min ((1 - x) * 2) (x * 2) with hz
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · have hz₀ : 0 ≤ z := le_min (by linarith [hx.2]) (by linarith [hx.1])
    set u := min (2 * (1 - x)) (2 * (x - 1 / 2)) with hu
    have huz : u ≤ z := by
      apply le_min
      · linarith [min_le_left (2 * (1 - x)) (2 * (x - 1 / 2))]
      · linarith [min_le_right (2 * (1 - x)) (2 * (x - 1 / 2))]
    rw [intervalIntegral.integral_of_le hz₀]
    have hcong : EqOn (fun t => c * f (x + 1 / 2 * t) *
          box (1 / 2) 1 2 (x - 1 / 2 * t)) (box 0 u (c * 2)) (Ioc 0 z) := by
      intro t ht
      have ht₀ := ht.1
      have ht₁ := (ht.2).trans (min_le_left ((1 - x) * 2) (x * 2))
      change c * f (x + 1 / 2 * t) * box (1 / 2) 1 2 (x - 1 / 2 * t) =
          box 0 u (c * 2) t
      by_cases h : t < u
      · have ha : t < 2 * (1 - x) := h.trans_le (min_le_left _ _)
        have hb : t < 2 * (x - 1 / 2) := h.trans_le (min_le_right _ _)
        have ha' : x + 1 / 2 * t ∈ Ioo (1 / 2 : ℝ) 1 :=
          ⟨by linarith, by linarith⟩
        have hb' : x - 1 / 2 * t ∈ Ioo (1 / 2 : ℝ) 1 :=
          ⟨by linarith, by linarith [hx.2]⟩
        rw [box_mem hb', hone _ ha', box_mem (mem_Ioo.mpr ⟨ht₀, h⟩), mul_one]
      · rw [box_notMem fun ht' => h ht'.2]
        by_cases ha : 1 ≤ x + 1 / 2 * t
        · rw [hout _ ha, mul_zero, zero_mul]
        · have hb : x - 1 / 2 * t ∉ Ioo (1 / 2 : ℝ) 1 := by
            intro hb
            apply h
            exact lt_min (by linarith) (by linarith [hb.1])
          rw [box_notMem hb, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioc hcong]
    have hsub : Ioo 0 u ⊆ Ioc 0 z := fun _ ht => ⟨ht.1, ht.2.le.trans huz⟩
    change (∫ t in Ioc 0 z, (Ioo 0 u).indicator (fun _ => c * 2) t) = c * tent x
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub,
      ← integral_indicator measurableSet_Ioo]
    change (∫ t, box 0 u (c * 2) t) = c * tent x
    rw [box_int, sub_zero]
    unfold tent
    rw [← hu]
    ring
  · have hz₀ : z ≤ 0 := by
      by_cases h : x < 0
      · exact (min_le_right _ _).trans (by linarith)
      · have h' : 1 < x := lt_of_not_ge (fun h' => hx ⟨le_of_not_gt h, h'⟩)
        exact (min_le_left _ _).trans (by linarith)
    rw [tent_outside hx, mul_zero]
    conv_rhs => rw [← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := z) (μ := volume)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge hz₀]
    intro t ht
    change c * f (x + 1 / 2 * t) * box (1 / 2) 1 2 (x - 1 / 2 * t) = 0
    by_cases h : x < 0
    · rw [hzero _ (by linarith [ht.2]), mul_zero, zero_mul]
    · have h' : 1 < x := lt_of_not_ge (fun h' => hx ⟨le_of_not_gt h, h'⟩)
      have hb : x - 1 / 2 * t ∉ Ioo (1 / 2 : ℝ) 1 := fun hb => by linarith [hb.2, ht.2]
      rw [box_notMem hb, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_158654.main := by
  let f := box 0 1 1
  let g := fun x => box 0 (1 / 4) 2 x + box (1 / 2) 1 1 x
  let b := box (1 / 2) 1 2
  let c := (∫ x, tent x)⁻¹
  have hc : 0 < c := inv_pos.mpr tent_int_pos
  refine ⟨1 / 2, c, fun x => c * tent x, f, g, b, by norm_num [mem_Ioo], hc, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨tent_integrable.const_mul _, fun x => mul_nonneg hc.le (tent_nonneg x),
      fun x hx => by simp [tent_outside hx], ?_⟩
    rw [integral_const_mul]
    exact inv_mul_cancel₀ (ne_of_gt tent_int_pos)
  · refine ⟨box_integrable .., box_nonneg (by norm_num), ?_, ?_⟩
    · exact fun x => box_outside le_rfl le_rfl
    · dsimp [f]
      rw [box_int]
      norm_num
  · refine ⟨(box_integrable ..).add (box_integrable ..),
      fun x => add_nonneg (box_nonneg (by norm_num) x) (box_nonneg (by norm_num) x),
      ?_, ?_⟩
    · intro x hx
      dsimp [g]
      rw [box_outside le_rfl (by norm_num) hx, box_outside (by norm_num) le_rfl hx, add_zero]
    · dsimp [g]
      rw [integral_add (box_integrable ..) (box_integrable ..), box_int, box_int]
      norm_num
  · refine ⟨box_integrable .., box_nonneg (by norm_num), ?_, ?_⟩
    · exact fun x => box_outside (by norm_num) le_rfl
    · dsimp [b]
      rw [box_int]
      norm_num
  · intro h
    have hs : Ioo (0 : ℝ) (1 / 4) ⊆ {x | f x ≠ g x} := by
      intro x hx
      have h₁ : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
      have h₂ : x ∉ Ioo (1 / 2 : ℝ) 1 := fun h₂ => by linarith [hx.2, h₂.1]
      change box 0 1 1 x ≠ box 0 (1 / 4) 2 x + box (1 / 2) 1 1 x
      rw [box_mem h₁, box_mem hx, box_notMem h₂]
      norm_num
    have hz' := measure_mono_null hs (ae_iff.mp h)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz'
    norm_num at hz'
  all_goals apply response _ _ _ c <;> intro y hy <;> simp [f, g, box, mem_Ioo, indicator_apply] at hy ⊢ <;> grind
