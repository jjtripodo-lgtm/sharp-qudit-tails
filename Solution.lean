module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section
section
-- PaperOne
open MeasureTheory Filter Topology
noncomputable section
namespace PaperOne

/-- A seed response lies in [0,1]. Taking its q-th power performs the
balancing step even at q = 1, without splitting into two tail events. -/
theorem response_bound {a t C L q : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht : 0 < t) (hc : 0 ≤ C) (hl : 0 ≤ L) (hq : 1 ≤ q)
    (h : a ≤ C * Real.sqrt L * t ^ q) :
    a / t ≤ C ^ q⁻¹ * L ^ (1 / (2*q)) := by
  have hq' : 0 < q := by linarith
  have h1 : a ^ q ≤ a := by
    rcases ha.eq_or_lt with he|hp
    · rw [← he, Real.zero_rpow hq'.ne']
    · simpa using Real.rpow_le_rpow_of_exponent_ge hp ha' hq
  have h2 : (a / t) ^ q ≤ C * Real.sqrt L := by
    rw [Real.div_rpow ha ht.le]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos ht q)).mpr (h1.trans h)
  have hh := Real.rpow_le_rpow (by positivity) h2 (inv_nonneg.mpr hq'.le)
  rw [Real.rpow_rpow_inv (by positivity) hq'.ne', Real.mul_rpow hc (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hl] at hh
  convert hh using 3
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Measure-theoretic end of the converse. The spectral flatness estimate
and seedwise little-o are explicit inputs, not postulated axioms. -/
theorem divergent_moment (L : Ω → ℕ) (a : ℕ → Ω → ℝ) (t : ℕ → ℝ)
    {q C : ℝ} (hq : 1 ≤ q) (hc : 0 ≤ C) (ht : ∀ n, 0 < t n)
    (hmeas : ∀ n, AEStronglyMeasurable (a n) μ)
    (hex : ∀ n, ∫ w, a n w ∂μ = t n)
    (hflat : ∀ n, ∀ᵐ w ∂μ, 0 ≤ a n w ∧ a n w ≤ 1 ∧
      a n w ≤ C * Real.sqrt (L w) * (t n) ^ q)
    (hzero : ∀ᵐ w ∂μ, Tendsto (fun n => a n w / t n) atTop (𝓝 0)) :
    ¬ Integrable (fun w => (L w : ℝ) ^ (1/(2*q))) μ := by
  intro hi
  have lim := tendsto_integral_of_dominated_convergence
    (F := fun n w => a n w / t n) (f := fun _ => (0 : ℝ)) _
    (fun n => by simpa only [div_eq_mul_inv] using (hmeas n).mul_const (t n)⁻¹) (hi.const_mul (C ^ q⁻¹))
    (by
      intro n
      filter_upwards [hflat n] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hw.1 (ht n).le)]
      exact response_bound hw.1 hw.2.1 (ht n) hc (Nat.cast_nonneg _) hq hw.2.2)
    hzero
  have hl : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa only [integral_div, hex, div_self (ht _).ne', integral_zero] using lim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hl)


/-- Tail bounds in terms of the actual seed distribution. -/
def Tail (μ : Measure Ω) (L : Ω → ℕ) (b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    μ {w | x < (L w : ℝ)} ≤ ENNReal.ofReal (C * x ^ (-b))

theorem below_moment [IsProbabilityMeasure μ] {L : Ω → ℕ} (hm : Measurable L)
    {a b : ℝ} (ha : 0 < a) (hb : a < b) (ht : Tail μ L b) :
    Integrable (fun w => (L w : ℝ) ^ a) μ := by
  obtain ⟨C,hc,h⟩ := ht
  let f := fun w => (L w : ℝ) ^ a
  have hf : Measurable f := (measurable_of_countable (fun i : ℕ => (i:ℝ) ^ a)).comp hm
  have hp : 0 ≤ᵐ[μ] f := Eventually.of_forall fun w => Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩
  rw [lintegral_eq_lintegral_meas_lt μ hp hf.aemeasurable]
  have hu : Set.Ioi (0:ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · exact fun h0 => (le_or_gt t 1).imp_left (fun hl => ⟨h0, hl⟩)
    · rintro (h0|h0)
      · exact h0.1
      · exact zero_lt_one.trans h0
  rw [hu]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · refine lt_of_le_of_lt (lintegral_mono (g := fun _ => (1 : ENNReal))
        (fun _ => prob_le_one)) ?_
    simp [Real.volume_Ioc]
  · have he : a⁻¹ * (-b) < -1 := by
      rw [inv_mul_eq_div, div_lt_iff₀ ha]
      linarith
    have hi : Integrable (fun t : ℝ => C * t ^ (a⁻¹ * (-b)))
        (volume.restrict (Set.Ioi 1)) :=
      (integrableOn_Ioi_rpow_of_lt he zero_lt_one).integrable.const_mul C
    have nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1:ℝ))] (fun t : ℝ => C * t ^ (a⁻¹ * (-b))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hc (Real.rpow_nonneg (zero_le_one.trans (le_of_lt ht)) _)
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) ((hasFiniteIntegral_iff_ofReal nn).mp hi.hasFiniteIntegral)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 1 < t at ht
    have htp : 0 < t := by linarith
    have e : {w | t < f w} = {w | t ^ a⁻¹ < (L w : ℝ)} := by
      ext w
      change t < (L w : ℝ) ^ a ↔ _
      rw [← Real.rpow_lt_rpow_iff htp.le (by positivity) (inv_pos.mpr ha),
        Real.rpow_rpow_inv (Nat.cast_nonneg _) ha.ne']
      rfl
    rw [e, Real.rpow_mul htp.le]
    exact h _ (Real.one_le_rpow ht.le (by positivity))
end PaperOne
end
end

section
-- Bounds
open MeasureTheory Filter Topology
noncomputable section
namespace PaperOne
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Passing from mesh levels to arbitrary thresholds, including thresholds
below the first alphabet bound. For the manuscript choose y = 4^(d-2). -/
theorem geometric_tail (L : Ω → ℕ) {A B y b : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hy : 1 < y) (hb : 0 < b) (hscale : y ^ b = 4)
    (h : ∀ n : ℕ, μ {w | A * y^n < (L w : ℝ)} ≤ ENNReal.ofReal (B / 4^n)) :
    Tail μ L b := by
  have Apos := zero_lt_one.trans_le hA
  have yp := zero_lt_one.trans hy
  refine ⟨max 1 (4 * B) * A ^ b, by positivity, ?_⟩
  intro x hx
  have xp := zero_lt_one.trans_le hx
  rw [Real.rpow_neg xp.le, ← div_eq_mul_inv]
  rcases le_or_gt A x with hax|hax
  · obtain ⟨n,hl,hu⟩ := exists_nat_pow_near ((one_le_div Apos).mpr hax) hy
    refine (measure_mono (s := {w | x < (L w : ℝ)}) (t := {w | A * y^n < (L w : ℝ)})
      (fun _ hw => lt_of_le_of_lt (show A * y^n ≤ x by rw [mul_comm]; exact (le_div_iff₀ Apos).mp hl) hw)).trans ?_
    refine (h n).trans (ENNReal.ofReal_le_ofReal ?_)
    have powbd := Real.rpow_le_rpow xp.le ((div_lt_iff₀ Apos).mp hu).le hb.le
    rw [Real.mul_rpow (by positivity) Apos.le, ← Real.rpow_natCast_mul yp.le,
      mul_comm ((↑(n+1 : ℕ) : ℝ)), Real.rpow_mul_natCast yp.le, hscale, pow_succ] at powbd
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ B * (4 ^ n * 4 * A ^ b) := mul_le_mul_of_nonneg_left powbd hB
      _ = 4 * B * A ^ b * 4 ^ n := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [one_le_div (by positivity)]
    exact (Real.rpow_le_rpow xp.le hax.le hb.le).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _))

/-- Once the orbit averages satisfy the displayed estimates, every
strictly larger tail exponent is impossible. -/
theorem no_faster_tail (d : ℕ) (hd : 4 ≤ d) (L : Ω → ℕ) (hm : Measurable L)
    (a : ℕ → Ω → ℝ) (t : ℕ → ℝ) {C : ℝ} (hc : 0 ≤ C) (ht : ∀ n, 0 < t n)
    (hmeas : ∀ n, AEStronglyMeasurable (a n) μ)
    (hex : ∀ n, ∫ w, a n w ∂μ = t n)
    (hflat : ∀ n, ∀ᵐ w ∂μ, 0 ≤ a n w ∧ a n w ≤ 1 ∧
      a n w ≤ C * Real.sqrt (L w) * (t n) ^ (((d:ℝ)-2)/2))
    (hzero : ∀ᵐ w ∂μ, Tendsto (fun n => a n w / t n) atTop (𝓝 0))
    {b : ℝ} (hb : 1/((d:ℝ)-2) < b) : ¬ Tail μ L b := by
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  intro h
  apply divergent_moment L a t (q := ((d:ℝ)-2)/2) (by linarith) hc ht hmeas hex hflat hzero
  rw [show 2 * (((d:ℝ)-2)/2) = (d:ℝ)-2 by ring]
  exact below_moment hm (by have : 0 < (d:ℝ)-2 := by linarith
                            positivity) hb h
end PaperOne
end
end

section
-- Refinement
open MeasureTheory Filter Topology Finset
noncomputable section
namespace PaperOne

/-- A row of the normalized subdivision kernel. The local hypothesis
says that one bright control forces all controls above half the guard. -/
theorem guard_increment {ι : Type*} [Fintype ι] (p W : ι → ℝ)
    (hw : ∀ i, 0 ≤ W i) (hw1 : ∑ i, W i = 1)
    (g : ℝ) (hg : 0 ≤ g)
    (hbright : (∃ i, 4*g < p i) → ∀ i, 2*g ≤ p i) :
    let child := ∑ i, W i * p i
    let old := ∑ i, W i * max (p i - 4*g) 0
    0 ≤ max (child - g) 0 - old ∧ max (child - g) 0 - old ≤ 3*g := by
  intro child old
  have shift (x : ℝ) : ∑ i, W i * (p i - x) = child - x := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul, child]
  have ho : 0 ≤ old := sum_nonneg (fun i _ => mul_nonneg (hw i) (le_max_right _ _))
  constructor
  · rw [sub_nonneg]
    by_cases h : ∃ i, 4*g < p i
    · apply le_trans _ (le_max_left _ _)
      calc
        old ≤ ∑ i, W i * (p i - 2*g) := by
          apply sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (max_le (by linarith) (sub_nonneg.mpr (hbright h i))) (hw i)
        _ = child - 2*g := shift _
        _ ≤ _ := by linarith
    · push Not at h
      have hz : old = 0 := sum_eq_zero fun i _ => by
        rw [max_eq_right (sub_nonpos.mpr (h i)), mul_zero]
      exact hz.le.trans (le_max_right _ _)
  · have hlo : child - 4*g ≤ old := by
      rw [← shift]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i)
    rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)

theorem bright_saturation {ι : Type*} [Fintype ι] (p W : ι → ℝ)
    (hw : ∀ i, 0 ≤ W i) (hw1 : ∑ i, W i = 1) (g : ℝ) (hg : 0 ≤ g)
    (h : ∀ i, 4*g ≤ p i) :
    max ((∑ i, W i * p i) - g) 0 - (∑ i, W i * max (p i - 4*g) 0) = 3*g := by
  have he : (∑ i, W i * max (p i - 4*g) 0) = (∑ i, W i * p i) - 4*g := by
    simp_rw [fun i => max_eq_left (sub_nonneg.mpr (h i)), mul_sub, sum_sub_distrib,
      ← sum_mul, hw1, one_mul]
  have hb : 4*g ≤ ∑ i, W i * p i := by
    calc
      _ = ∑ i, W i * (4*g) := by rw [← sum_mul, hw1, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
  rw [he, max_eq_left (by linarith)]
  ring

/-- The reference outcome retains at least half of the new mass. -/
theorem reserve {ι : Type*} [Fintype ι] (u g : ι → ℝ)
    (h : ∀ i, u i ≤ 3 * g i) :
    3 * ∑ i, g i ≤ 6 * (∑ i, g i) - ∑ i, u i := by
  have h1 := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← mul_sum] at h1
  linarith

/-- Conditional on a threshold set of size n missing the queried label,
the miss probability is the product of n independent factors. -/
theorem hash_miss (H n : ℕ) (hh : 1 ≤ H) (hn : 3*n ≤ H) :
    (2:ℝ)/3 ≤ (1 - 1/(H:ℝ))^n := by
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast hh
  have h2 : 3*(n:ℝ) ≤ H := by exact_mod_cast hn
  have h3 : (1:ℝ)/(H:ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [sub_eq_add_neg]
  apply le_trans _ (one_add_mul_le_pow (by linarith) _)
  have h4 : (n:ℝ)/H ≤ 1/3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [mul_neg, ← mul_div_assoc, mul_one]
  linarith

theorem hash_unbiased {q b p : ℝ} (hb : 0 < b) (hp : 2/3 ≤ p) :
    0 ≤ (2*p)⁻¹ ∧ (2*p)⁻¹ ≤ 1 ∧ (2*b)*(q/b)*p*(2*p)⁻¹ = q := by
  have hp' : 0 < p := by linarith
  refine ⟨by positivity, inv_le_one_of_one_le₀ (by linarith), ?_⟩
  field_simp

/-- Compatibility is used exactly once per subdivision. -/
theorem transport {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → ℝ) (v : κ → ℝ) (W : κ → ι → ℝ)
    (h : ∀ i, u i = ∑ j, v j * W j i) (f : ι → ℝ) :
    (∑ j, v j * ∑ i, W j i * f i) = ∑ i, u i * f i := by
  simp_rw [h, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem telescoping (p : ℕ → ℝ) (N : ℕ) :
    p 0 + ∑ n ∈ range N, (p (n+1) - p n) = p N := by
  rw [sum_range_sub]
  ring
end PaperOne
end
end

section
-- Jacobi
open Set Finset
noncomputable section
namespace PaperOne

def eig (d n : ℕ) := (n:ℝ) * ((n:ℝ) + d - 1)

/-- Already differentiated endpoint recurrence. No division by a
derivative, so this also includes all indices past the degree. -/
theorem endpoint (d n : ℕ) (D : ℕ → ℝ)
    (h : ∀ k : ℕ, ((k:ℝ)+1) * D (k+1) = (eig d k - eig d n) * D k) (j : ℕ) :
    (j.factorial:ℝ) * D j = D 0 * ∏ k ∈ range j, (eig d k - eig d n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, prod_range_succ]
    calc
      _ = (j.factorial:ℝ) * (((j:ℝ)+1) * D (j+1)) := by ring
      _ = ((j.factorial:ℝ) * D j) * (eig d j - eig d n) := by rw [h]; ring
      _ = _ := by rw [ih]; ring

theorem endpoint_zero (d n : ℕ) (D : ℕ → ℝ)
    (h : ∀ k : ℕ, ((k:ℝ)+1) * D (k+1) = (eig d k - eig d n) * D k)
    {j : ℕ} (hj : n < j) : D j = 0 := by
  have e := endpoint d n D h j
  rw [prod_eq_zero (mem_range.mpr hj) (sub_self _), mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

/-- An energy estimate for the differentiated Jacobi equation in angle
coordinates. The damping coefficient need not be defined continuously
at zero. Use the energy multiplied by the positive eigenvalue. -/
theorem energy {u v c : ℝ → ℝ} {L K b : ℝ} (hL : 0 < L) (hK : 0 ≤ K)
    (hu : ContinuousOn u (Icc 0 b)) (hv : ContinuousOn v (Icc 0 b)) (h0 : v 0 = 0)
    (hdu : ∀ t ∈ Ioo 0 b, HasDerivAt u (v t) t)
    (hdv : ∀ t ∈ Ioo 0 b, HasDerivAt v (-c t * v t - L * u t) t)
    (hc : ∀ t ∈ Ioo 0 b, -K ≤ c t) {x : ℝ} (hx : x ∈ Icc 0 b) :
    |u x| ≤ Real.exp (K*x) * |u 0| := by
  let F := fun t => Real.exp (-(2*K*t)) * (L * (u t)^2 + (v t)^2)
  have hcont : ContinuousOn F (Icc 0 b) := by
    unfold F
    fun_prop
  have hanti : AntitoneOn F (Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hcont
    · rw [interior_Icc]
      intro t ht
      exact ((((hasDerivAt_id' t).const_mul (2*K)).neg.exp.mul
        ((((hdu t ht).pow 2).const_mul L).add ((hdv t ht).pow 2))).differentiableAt).differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have dh := ((hasDerivAt_id' t).const_mul (2*K)).neg.exp.mul
        ((((hdu t ht).pow 2).const_mul L).add ((hdv t ht).pow 2))
      have hderiv : HasDerivAt F _ t := dh
      rw [hderiv.deriv]
      simp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply, mul_one, Nat.reduceSub, pow_one]
      push_cast
      have h1 : 0 ≤ Real.exp (-(2*K*t)) * (K+c t) * v t ^ 2 :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith [hc t ht])) (sq_nonneg _)
      have h2 : 0 ≤ Real.exp (-(2*K*t)) * K * L * u t ^ 2 := by positivity
      linarith
  have hh := hanti (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  simp only [F, h0, mul_zero, Real.exp_zero, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero, Real.exp_neg] at hh
  have he := (inv_mul_le_iff₀ (Real.exp_pos _)).mp hh
  rw [show 2*K*x = K*x + K*x by ring, Real.exp_add] at he
  have hs : (|u x|)^2 ≤ (Real.exp (K*x) * |u 0|)^2 := by
    rw [mul_pow, sq_abs, sq_abs]
    apply (mul_le_mul_iff_right₀ hL).mp
    nlinarith [sq_nonneg (v x)]
  nlinarith [abs_nonneg (u x), mul_nonneg (Real.exp_pos (K*x)).le (abs_nonneg (u 0))]
end PaperOne
end
end

section
-- Construction
open Finset Filter Topology
noncomputable section
namespace PaperOne

def quad (t a b c : ℝ) := (1-t)^2*a + 2*t*(1-t)*b + t^2*c

theorem halves (t a b c : ℝ) :
    quad (t/2) a b c = quad t a ((a+b)/2) ((a+2*b+c)/4) ∧
    quad ((1+t)/2) a b c = quad t ((a+2*b+c)/4) ((b+c)/2) c := by
  unfold quad
  constructor <;> ring

theorem node_formula (A B C x h t : ℝ) :
    let f := fun z : ℝ => A*z^2 + B*z + C
    f (x+h*t) = quad t (f x) (f (x+h/2)-h^2/8*(2*A)) (f (x+h)) := by
  dsimp [quad]
  ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem normalize_row (w n p : ι → ℝ) (s : ℝ) (hn : ∀ i, 0 < n i)
    (hw : ∀ i, 0 ≤ w i) (hs : s = ∑ i, w i * n i) (hp : 0 < s) :
    (∀ i, 0 ≤ w i * n i / s) ∧ (∑ i, w i * n i / s) = 1 ∧
    (∑ i, w i * n i / s * (p i / n i)) = (∑ i, w i * p i) / s := by
  refine ⟨fun i => div_nonneg (mul_nonneg (hw i) (hn i).le) hp.le, ?_, ?_⟩
  · rw [← sum_div, ← hs, div_self hp.ne']
  · rw [sum_div]
    apply sum_congr rfl
    intro i _
    have hn' := hn i
    field_simp

omit [Fintype ι] in
theorem normalized_compatibility (u : ι → ℝ) (v : κ → ℝ) (W : κ → ι → ℝ)
    (n : ι → ℝ) (m : κ → ℝ) (D : ℝ) (hm : ∀ j, 0 < m j)
    (h : ∀ i, u i = ∑ j, v j * W j i) (i : ι) :
    u i * n i / D = ∑ j, (v j * m j / D) * (W j i * n i / m j) := by
  rw [h i, sum_mul, sum_div]
  apply sum_congr rfl
  intro j _
  have hj := hm j
  field_simp

/-- Positive decoder differences give a probability vector. -/
theorem decoder (old new : ι → ℝ) (a b : ℝ) (hab : a < b)
    (ha : ∑ i, old i = a) (hb : ∑ i, new i = b) (h : ∀ i, old i ≤ new i) :
    (∀ i, 0 ≤ (new i - old i) / (b-a)) ∧ ∑ i, (new i - old i) / (b-a) = 1 := by
  refine ⟨fun i => div_nonneg (sub_nonneg.mpr (h i)) (sub_nonneg.mpr hab.le), ?_⟩
  rw [← sum_div, sum_sub_distrib, hb, ha, div_self (sub_ne_zero.mpr hab.ne')]

/-- Exact infinite mixture for any fixed preparation and output, given the
compatible transition rows and a geometric error on each cumulative sum. -/
theorem mixture (v f : ℕ → ι → ℝ) (W : ℕ → ι → ι → ℝ)
    (h : ∀ n i, v n i = ∑ j, v (n+1) j * W n j i)
    (hv : ∀ n i, 0 ≤ v n i)
    (hinc : ∀ n j, ∑ i, W n j i * f n i ≤ f (n+1) j)
    (a C : ℝ) (he : ∀ n, |(∑ i, v n i * f n i) - a| ≤ C * (1/4:ℝ)^n) :
    HasSum (fun n : ℕ => ∑ j, v (n+1) j * (f (n+1) j - ∑ i, W n j i * f n i))
      (a - ∑ i, v 0 i * f 0 i) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n =>
    sum_nonneg fun i _ => mul_nonneg (hv (n+1) i) (sub_nonneg.mpr (hinc n i))) _).mpr
  have ht : Tendsto (fun n => ∑ i, v n i * f n i) atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht0 := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 < 1)).const_mul C
    rw [mul_zero] at ht0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
      (fun _ => norm_nonneg _) (fun n => by simpa only [Real.norm_eq_abs] using he n)
  have step (n : ℕ) : (∑ j, v (n+1) j * (f (n+1) j - ∑ i, W n j i * f n i)) =
      (∑ j, v (n+1) j * f (n+1) j) - ∑ i, v n i * f n i := by
    simp only [mul_sub, sum_sub_distrib, transport (v n) (v (n+1)) (W n) (h n) (f n)]
  simp_rw [step]
  have tel (N : ℕ) := sum_range_sub (fun n => ∑ i, v n i * f n i) N
  simp_rw [tel]
  exact ht.sub_const _
end PaperOne
end
end

section
-- Converse
open MeasureTheory Filter Topology Finset
noncomputable section
namespace PaperOne

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Each entry is a single label's averaged contribution. Index 0 is
orthogonality, n+1 ranges over positive fidelities tending to zero.
A and B are the squared-integrable encoder and decoder norms. -/
def response (L : Ω → ℕ) (a : ℕ → Ω → ℕ → ℝ) (n : ℕ) (w : Ω) :=
  ∑ i ∈ range (L w), a n w i

theorem orbit_converse (L : Ω → ℕ) (a : ℕ → Ω → ℕ → ℝ)
    (A B : Ω → ℕ → ℝ) (t : ℕ → ℝ) {q C : ℝ} (hq : 1 ≤ q)
    (hc : 0 ≤ C) (ht : ∀ n, 0 < t n)
    (hmeas : ∀ n, AEStronglyMeasurable (response L a n) μ)
    (hn : ∀ n w i, 0 ≤ a n w i)
    (hub : ∀ n w, response L a n w ≤ 1)
    (hA : ∀ w, ∑ i ∈ range (L w), (A w i)^2 ≤ 1)
    (hB : ∀ w i, (B w i)^2 ≤ 1)
    (hz : ∫ w, response L a 0 w ∂μ = 0)
    (hex : ∀ n, ∫ w, response L a (n+1) w ∂μ = t n)
    (hflat : ∀ w i, a 0 w i = 0 →
      (∀ n, a (n+1) w i ≤ A w i * B w i * (C * (t n)^q)) ∧
      Tendsto (fun n => a (n+1) w i / t n) atTop (𝓝 0)) :
    ¬ Integrable (fun w => (L w : ℝ) ^ (1/(2*q))) μ := by
  have hnn : ∀ n w, 0 ≤ response L a n w :=
    fun n w => sum_nonneg fun i _ => hn n w i
  have hi : Integrable (response L a 0) μ := by
    apply (integrable_const (1:ℝ)).mono' (hmeas 0)
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn _ _)]
      exact hub _ _
  have z : ∀ᵐ w ∂μ, ∀ i ∈ range (L w), a 0 w i = 0 := by
    have z0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall (hnn 0)) hi).mp hz
    filter_upwards [z0] with w hw
    exact (sum_eq_zero_iff_of_nonneg (fun i _ => hn 0 w i)).mp hw
  apply divergent_moment L (fun n => response L a (n+1)) t hq hc ht
    (fun n => hmeas _) hex
  · intro n
    filter_upwards [z] with w hw
    refine ⟨hnn _ _, hub _ _, ?_⟩
    have hsum : ∑ i ∈ range (L w), (B w i)^2 ≤ (L w:ℝ) := by
      simpa using sum_le_sum (s := range (L w)) (fun i _ => hB w i)
    have hcs := sum_mul_sq_le_sq_mul_sq (range (L w)) (A w) (B w)
    have hu : (∑ i ∈ range (L w), A w i * B w i)^2 ≤ (L w:ℝ) := by
      refine hcs.trans ((mul_le_mul_of_nonneg_right (hA w)
        (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_)
      rwa [one_mul]
    have hs : ∑ i ∈ range (L w), A w i * B w i ≤ Real.sqrt (L w) :=
      Real.le_sqrt_of_sq_le hu
    calc
      _ ≤ ∑ i ∈ range (L w), A w i * B w i * (C * (t n)^q) :=
        sum_le_sum fun i h => (hflat w i (hw i h)).1 n
      _ = (∑ i ∈ range (L w), A w i * B w i) * (C * (t n)^q) := (sum_mul ..).symm
      _ ≤ Real.sqrt (L w) * (C * (t n)^q) :=
        mul_le_mul_of_nonneg_right hs (mul_nonneg hc (Real.rpow_nonneg (ht n).le _))
      _ = _ := by ring
  · filter_upwards [z] with w hw
    have hlim := tendsto_finsetSum (f := fun i (n : ℕ) => a (n+1) w i / t n)
      (a := fun _ => (0:ℝ)) (range (L w)) (fun i h => (hflat w i (hw i h)).2)
    simpa only [response, sum_div, sum_const_zero] using hlim
end PaperOne
end
end

section
-- Hash
open Finset MeasureTheory Set
noncomputable section
namespace PaperOne

/-- Sum over an actual uniform hash table, including all unused keys.
The product is the indicator of both F i = b and no exceptional key
hitting b. Dividing each coordinate by H supplies the table probability. -/
def hit {I : Type*} [DecidableEq I] {H : ℕ} (i : I) (T : Finset I)
    (b : Fin H) (j : I) (k : Fin H) : ℝ :=
  if j = i then (if k = b then 1 else 0) / (H:ℝ)
  else if j ∈ T then (1 - (if k = b then 1 else 0)) / (H:ℝ)
  else 1 / (H:ℝ)

theorem table_miss {I : Type*} [Fintype I] [DecidableEq I] {H : ℕ}
    (hh : 1 ≤ H) (i : I) (T : Finset I) (hi : i ∉ T) :
    (∑ b : Fin H, ∑ F : I → Fin H, ∏ j, hit i T b j (F j)) =
      (1 - 1/(H:ℝ)) ^ T.card := by
  have hp : (0:ℝ) < H := by exact_mod_cast hh
  have row (b : Fin H) (j : I) : (∑ k, hit i T b j k) =
      (if j = i then 1/(H:ℝ) else 1) * (if j ∈ T then 1 - 1/(H:ℝ) else 1) := by
    by_cases e : j = i
    · subst j
      simp [hit, hi, ← sum_div]
    · by_cases hj : j ∈ T
      · simp [hit, e, hj, ← sum_div, sum_sub_distrib]
        field_simp
      · simp [hit, e, hj, hp.ne']
  have single (b : Fin H) : (∑ F : I → Fin H, ∏ j, hit i T b j (F j)) =
      1/(H:ℝ) * (1 - 1/(H:ℝ))^T.card := by
    rw [← Fintype.prod_sum (hit i T b)]
    simp_rw [row b]
    rw [prod_mul_distrib, ← prod_filter, ← prod_filter]
    have hs : (Finset.univ.filter (fun a => a = i)) = {i} := by ext; simp
    rw [hs]
    simp
  simp_rw [single]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Averaging over an independent uniform threshold in [0,1].
The event that i is eligible is exactly the closed interval shown. -/
theorem threshold {q b : ℝ} (hq : 0 ≤ q) (hb : 0 < b) (hqb : q ≤ b) :
    volume.real (Set.Icc (1-q/b) 1) = q/b := by
  have h0 : 0 ≤ q/b := div_nonneg hq hb.le
  have h1 : q/b ≤ 1 := (div_le_iff₀ hb).mpr (by simpa)
  rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  ring
end PaperOne
end
end

section
-- Spectrum
open Filter Topology
noncomputable section
namespace PaperOne

/-- A blockwise estimate for the Taylor remainder gives a bound on
the paired orbit response after cancellation of the Taylor terms. -/
theorem paired_remainder (c r : ℕ → ℝ) {M D : ℝ}
    (hd : 0 ≤ D) (hs : Summable (fun k => |c k|))
    (hm : ∑' k, |c k| ≤ M) (hr : ∀ k, |r k| ≤ D) :
    |∑' k, c k * r k| ≤ M * D := by
  have h (k : ℕ) : ‖c k * r k‖ ≤ |c k| * D := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hr k) (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h (hs.mul_right D))).trans
  apply (Summable.tsum_le_tsum h
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h (hs.mul_right D))
    (hs.mul_right D)).trans
  rw [hs.tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hm hd

/-- Dimension four needs cancellation of the first derivative. This is
the scalar paired form of strong convergence. Orthogonality of the
zero-order and first-order pairings must come from Sobolev locality. -/
theorem critical_slope (c base D : ℕ → ℝ) (φ : ℕ → ℕ → ℝ) (t : ℕ → ℝ)
    (hs : Summable (fun k => |c k|))
    (hs0 : Summable (fun k => c k * base k))
    (hsn : ∀ n, Summable (fun k => c k * φ n k))
    (hz : ∑' k, c k * base k = 0) (hd : ∑' k, c k * D k = 0)
    (hlim : ∀ k, Tendsto (fun n => (φ n k - base k) / t n) atTop (𝓝 (D k)))
    {C : ℝ} (hbound : ∀ n k, |(φ n k - base k) / t n| ≤ C) :
    Tendsto (fun n => (∑' k, c k * φ n k) / t n) atTop (𝓝 0) := by
  have hh := tendsto_tsum_of_dominated_convergence
    (f := fun n k => c k * ((φ n k - base k) / t n)) (g := fun k => c k * D k)
    (hs.mul_right C) (fun k => (hlim k).const_mul (c k)) (by
      apply Eventually.of_forall
      intro n k
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hbound n k) (abs_nonneg _))
  rw [hd] at hh
  refine hh.congr' (Eventually.of_forall ?_)
  intro n
  change (∑' k, c k * ((φ n k - base k) / t n)) = _
  simp_rw [← mul_div_assoc, mul_sub]
  rw [tsum_div_const, (hsn n).tsum_sub hs0, hz, sub_zero]

/-- The two regimes in the noninteger Taylor estimate, with z = 1+n.
Only z² t matters after removing the desired t^q factor. -/
theorem remainder_split {z t q j : ℝ} (hz : 0 < z) (ht : 0 < t)
    (h : (q ≤ j ∧ z^2*t ≤ 1) ∨ (j ≤ q ∧ 1 ≤ z^2*t)) :
    t^j * z^(2*j-2*q) ≤ t^q := by
  have hp : 0 < z^2*t := by positivity
  have ht' : (z^2*t)^(j-q) ≤ 1 := by
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
    · simpa using Real.rpow_le_rpow_of_exponent_ge hp h2 (sub_nonneg.mpr h1)
    · simpa using Real.rpow_le_rpow_of_exponent_le h2 (sub_nonpos.mpr h1)
  have eq : (z^2*t)^(j-q) = t^j*z^(2*j-2*q)/t^q := by
    rw [Real.mul_rpow (sq_nonneg z) ht.le, ← Real.rpow_natCast_mul hz.le,
      Real.rpow_sub ht]
    push_cast
    rw [mul_sub]
    ring
  rw [eq] at ht'
  exact (div_le_one (Real.rpow_pos_of_pos ht q)).mp ht'
end PaperOne
end
end

section
-- Protocol
open MeasureTheory Filter Topology Finset
noncomputable section
namespace PaperOne
variable {Ω X G : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace G]

/-- The binary part of an exact public-seed protocol. Encoders and the
first-outcome decoder are kernels padded to natural-number labels. -/
structure Binary (μ : Measure Ω) (p : X → X → ℝ) where
  L : Ω → ℕ
  lm : Measurable L
  A : ℕ → Ω → X → ℝ
  B : ℕ → Ω → X → ℝ
  am : ∀ i, Measurable (Function.uncurry (A i))
  bm : ∀ i, Measurable (Function.uncurry (B i))
  ar : ∀ i w x, A i w x ∈ Set.Icc (0:ℝ) 1
  br : ∀ i w y, B i w y ∈ Set.Icc (0:ℝ) 1
  total : ∀ w x, ∑ i ∈ range (L w), A i w x = 1
  exact_pair : ∀ x y, ∫ w, (∑ i ∈ range (L w), A i w x * B i w y) ∂μ = p x y

/-- All geometric input to the converse. The same first coordinate x
is used at every fidelity. The decoder norm is bounded by one. -/
structure FlatOrbit (ν : Measure G) (p : X → X → ℝ) (q : ℝ) where
  x : G → X
  y : ℕ → G → X
  xm : Measurable x
  ym : ∀ n, Measurable (y n)
  t : ℕ → ℝ
  ht : ∀ n, 0 < t n
  zero : ∀ g, p (x g) (y 0 g) = 0
  pair : ∀ n g, p (x g) (y (n+1) g) = t n
  C : ℝ
  hc : 0 ≤ C
  flat : ∀ A B : X → ℝ, Measurable A → Measurable B →
    (∀ z, A z ∈ Set.Icc (0:ℝ) 1) → (∀ z, B z ∈ Set.Icc (0:ℝ) 1) →
    (∫ g, A (x g) * B (y 0 g) ∂ν) = 0 →
    (∀ n, (∫ g, A (x g) * B (y (n+1) g) ∂ν) ≤
      Real.sqrt (∫ g, A (x g) ∂ν) * 1 * (C * (t n)^q)) ∧
    Tendsto (fun n => (∫ g, A (x g) * B (y (n+1) g) ∂ν) / t n) atTop (𝓝 0)

variable {μ : Measure Ω} {ν : Measure G} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem bounded_integrable {f : Ω → ℝ} (hm : Measurable f)
    (hr : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : Integrable f μ := by
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hr x).1]
    exact (hr x).2

/-- The only substantive missing converse input is a FlatOrbit for the
quantum response kernel. Measurability of the variable-length sum, Fubini,
the exceptional set, label-count exponent and endpoint are proved here. -/
theorem protocol_endpoint {p : X → X → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (P : Binary μ p) (R : FlatOrbit ν p q) :
    ¬ Integrable (fun w => (P.L w : ℝ) ^ (1/(2*q))) μ := by
  let f := fun (n i : ℕ) w g => P.A i w (R.x g) * P.B i w (R.y n g)
  let F := fun n w g => ∑ i ∈ range (P.L w), f n i w g
  let a := fun n w i => ∫ g, f n i w g ∂ν
  have fm (n i) : Measurable (Function.uncurry (f n i)) :=
    ((P.am i).comp (measurable_fst.prodMk (R.xm.comp measurable_snd))).mul
      ((P.bm i).comp (measurable_fst.prodMk ((R.ym n).comp measurable_snd)))
  have fr (n i w g) : f n i w g ∈ Set.Icc (0:ℝ) (P.A i w (R.x g)) :=
    ⟨mul_nonneg (P.ar _ _ _).1 (P.br _ _ _).1,
      mul_le_of_le_one_right (P.ar _ _ _).1 (P.br _ _ _).2⟩
  have FB (n w g) : F n w g ∈ Set.Icc (0:ℝ) 1 := by
    exact ⟨sum_nonneg fun i _ => (fr n i w g).1,
      (sum_le_sum fun i _ => (fr n i w g).2).trans (P.total w (R.x g)).le⟩
  have Fm (n) : Measurable (Function.uncurry (F n)) := by
    let S := fun z : (Ω × G) × ℕ => ∑ i ∈ range z.2, f n i z.1.1 z.1.2
    have hS : Measurable S := measurable_from_prod_countable_left fun k =>
      (range k).measurable_fun_sum fun i _ => fm n i
    exact hS.comp (measurable_id.prodMk (P.lm.comp measurable_fst))
  have Fi (n) : Integrable (Function.uncurry (F n)) (μ.prod ν) :=
    bounded_integrable (Fm n) fun z => FB n z.1 z.2
  have eq (n) : response P.L a n = fun w => ∫ g, F n w g ∂ν := by
    funext w
    symm
    apply integral_finsetSum
    intro i _
    exact bounded_integrable (fm n i).of_uncurry_left fun g =>
      ⟨(fr n i w g).1, (fr n i w g).2.trans (P.ar _ _ _).2⟩
  have avg (n) : (∫ w, response P.L a n w ∂μ) = ∫ g, p (R.x g) (R.y n g) ∂ν := by
    rw [eq, integral_integral_swap (Fi n)]
    exact integral_congr_ae (Eventually.of_forall fun g => P.exact_pair _ _)
  let U := fun w i => Real.sqrt (∫ g, P.A i w (R.x g) ∂ν)
  apply orbit_converse P.L a U (fun _ _ => 1) R.t hq R.hc R.ht
  · intro n
    rw [eq]
    exact (Fi n).integral_prod_left.aestronglyMeasurable
  · exact fun n w i => integral_nonneg fun g => (fr n i w g).1
  · intro n w
    rw [eq]
    have hh := integral_mono
      (bounded_integrable (μ := ν) (Fm n).of_uncurry_left (FB n w))
      (integrable_const (1:ℝ)) (fun g => (FB n w g).2)
    simpa using hh
  · intro w
    have sq (i) : (U w i)^2 = ∫ g, P.A i w (R.x g) ∂ν :=
      Real.sq_sqrt (integral_nonneg fun _ => (P.ar _ _ _).1)
    simp_rw [sq]
    rw [← integral_finsetSum (μ := ν) (f := fun i g => P.A i w (R.x g)) (range (P.L w)) (fun i _ => bounded_integrable
      ((P.am i).of_uncurry_left.comp R.xm) (fun _ => P.ar i w _))]
    simp [P.total]
  · intros; norm_num
  · simp [avg, R.zero]
  · intro n
    simp [avg, R.pair]
  · exact fun w i => R.flat (P.A i w) (P.B i w) (P.am i).of_uncurry_left
      (P.bm i).of_uncurry_left (P.ar i w) (P.br i w)

theorem sharp_obstruction {p : X → X → ℝ} (d : ℕ) (hd : 4 ≤ d)
    (P : Binary μ p) (R : FlatOrbit ν p (((d:ℝ)-2)/2))
    {b : ℝ} (hb : 1/((d:ℝ)-2) < b) : ¬ Tail μ P.L b := by
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  intro h
  apply protocol_endpoint (by linarith : 1 ≤ ((d:ℝ)-2)/2) P R
  rw [show 2 * (((d:ℝ)-2)/2) = (d:ℝ)-2 by ring]
  exact below_moment P.lm (by have : 0 < (d:ℝ)-2 := by linarith
                              positivity) hb h
end PaperOne
end
end

section
-- Quantum
open MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace PaperOne

abbrev Vec (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev Pure (d : ℕ) := {x : Vec d // ‖x‖ = 1}
def born {d : ℕ} (x y : Pure d) := ‖⟪x.val, y.val⟫_ℂ‖^2

variable {d : ℕ}
def tilt (x z : Pure d) (h : ⟪x.val,z.val⟫_ℂ = 0)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : Pure d :=
  ⟨(Real.sqrt t : ℂ) • x.val + (Real.sqrt (1-t) : ℂ) • z.val, by
    have ortho : ⟪(Real.sqrt t : ℂ) • x.val, (Real.sqrt (1-t) : ℂ) • z.val⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, h, mul_zero, mul_zero]
    have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ortho
    rw [norm_smul, norm_smul, x.property, z.property, mul_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt ht.1,
      Real.mul_self_sqrt (sub_nonneg.mpr ht.2)] at hh
    apply le_antisymm
    · nlinarith
    · nlinarith [norm_nonneg ((Real.sqrt t : ℂ) • x.val + (Real.sqrt (1-t) : ℂ) • z.val)]⟩

theorem tilt_born (x z : Pure d) (h : ⟪x.val,z.val⟫_ℂ = 0)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : born x (tilt x z h t ht) = t := by
  unfold born tilt
  simp only [inner_add_right, inner_smul_right, h, mul_zero, add_zero,
    inner_self_eq_norm_sq_to_K, x.property, RCLike.ofReal_one, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ht.1]

variable {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    {μ : Measure Ω} {ν : Measure G} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def rotate (u : ℂ) (hu : ‖u‖ = 1) (x : Pure d) : Pure d :=
  ⟨u • x.val, by rw [norm_smul, hu, x.property, one_mul]⟩

theorem rotate_born (u : ℂ) (hu : ‖u‖ = 1) (x y : Pure d) :
    born x (rotate u hu y) = born x y := by
  unfold born rotate
  simp only [inner_smul_right, norm_mul, hu, one_mul]

/-- Use a Haar frame and an independent uniform phase on the second input
when proving the remaining estimate. This permits arbitrary representatives.
The flatness hypothesis is on test functions and is independent of P. -/
theorem qudit_converse (hd : 4 ≤ d) (P : Binary μ (@born d))
    (x z : G → Pure d) (hx : Measurable x) (hz : Measurable z)
    (ho : ∀ g, ⟪(x g).val,(z g).val⟫_ℂ = 0)
    (u : G → ℂ) (hu : ∀ g, ‖u g‖ = 1) (hm : Measurable u)
    (t : ℕ → ℝ) (h0 : t 0 = 0) (ht : ∀ n, t n ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ n, 0 < t (n+1)) {C : ℝ} (hc : 0 ≤ C)
    (flat : ∀ A B : Pure d → ℝ, Measurable A → Measurable B →
      (∀ u, A u ∈ Set.Icc (0:ℝ) 1) → (∀ u, B u ∈ Set.Icc (0:ℝ) 1) →
      let f := fun n => ∫ g, A (x g) * B (rotate (u g) (hu g) (tilt (x g) (z g) (ho g) (t n) (ht n))) ∂ν
      f 0 = 0 → (∀ n, f (n+1) ≤ Real.sqrt (∫ g, A (x g) ∂ν) *
        (C * (t (n+1)) ^ (((d:ℝ)-2)/2))) ∧
        Tendsto (fun n => f (n+1) / t (n+1)) atTop (𝓝 0)) :
    (¬ Integrable (fun w => (P.L w : ℝ) ^ (1/((d:ℝ)-2))) μ) ∧
    ∀ b : ℝ, 1/((d:ℝ)-2) < b → ¬ Tail μ P.L b := by
  let R : FlatOrbit ν (@born d) (((d:ℝ)-2)/2) := {
    x := x
    y := fun n g => rotate (u g) (hu g) (tilt (x g) (z g) (ho g) (t n) (ht n))
    xm := hx
    ym := fun n => Measurable.subtype_mk (hm.smul ((hx.subtype_val.const_smul (Real.sqrt (t n) : ℂ)).add
      (hz.subtype_val.const_smul (Real.sqrt (1-t n) : ℂ))))
    t := fun n => t (n+1)
    ht := hp
    zero := fun g => (rotate_born _ _ _ _).trans ((tilt_born _ _ _ _ _).trans h0)
    pair := fun n g => (rotate_born _ _ _ _).trans (tilt_born _ _ _ _ _)
    C := C
    hc := hc
    flat := by
      intro A B hA hB ra rb
      simpa only [mul_one] using flat A B hA hB ra rb
  }
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hc' := protocol_endpoint (by linarith : 1 ≤ ((d:ℝ)-2)/2) P R
  rw [show 2 * (((d:ℝ)-2)/2) = (d:ℝ)-2 by ring] at hc'
  exact ⟨hc', fun _ hb => sharp_obstruction d hd P R hb⟩
end PaperOne
end
end

section
-- Level
open MeasureTheory
noncomputable section
namespace PaperOne
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Only level and label size enter the cost. In particular there is
no dependence on the receiver's number of outcomes. -/
theorem level_bound {d : ℕ} (hd : 4 ≤ d) (L level : Ω → ℕ)
    {A B : ℝ} (ha : 1 ≤ A) (hb : 0 ≤ B)
    (hcost : ∀ w, (L w:ℝ) ≤ A * ((4:ℝ)^((d:ℝ)-2))^(level w))
    (hlaw : ∀ n : ℕ, μ {w | n < level w} ≤ ENNReal.ofReal (B / 4^n)) :
    Tail μ L (1/((d:ℝ)-2)) := by
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 0 < (d:ℝ)-2 := by linarith
  have hy := Real.one_lt_rpow (by norm_num : (1:ℝ) < 4) h2
  apply geometric_tail L ha hb hy (by positivity)
  · rw [one_div, Real.rpow_rpow_inv (by norm_num) h2.ne']
  · intro n
    refine (measure_mono ?_).trans (hlaw n)
    intro w hw
    change n < level w
    by_contra! hn
    exact (not_lt.mpr ((hcost w).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy.le hn) (zero_le_one.trans ha)))) hw

/-- The critical upper tail and all subcritical moment bounds for any
measurable encoding with the displayed level law and alphabet budget. -/
theorem level_moments {d : ℕ} (hd : 4 ≤ d) (L level : Ω → ℕ)
    (hm : Measurable L) {A B : ℝ} (ha : 1 ≤ A) (hb : 0 ≤ B)
    (hcost : ∀ w, (L w:ℝ) ≤ A * ((4:ℝ)^((d:ℝ)-2))^(level w))
    (hlaw : ∀ n : ℕ, μ {w | n < level w} ≤ ENNReal.ofReal (B / 4^n))
    {a : ℝ} (ha' : 0 < a) (hb' : a < 1/((d:ℝ)-2)) :
    Integrable (fun w => (L w : ℝ)^a) μ :=
  below_moment hm ha' hb' (level_bound hd L level ha hb hcost hlaw)
end PaperOne
end
end

section
-- Radial
open Finset Set Filter Topology
noncomputable section
namespace PaperOne.Radial

def D (d n : ℕ) : ℕ → ℝ
  | 0 => (-1 : ℝ)^n / (Nat.choose (n+(d-2)) (d-2) : ℝ)
  | j+1 => (eig d j - eig d n) * D d n j / ((j:ℝ)+1)

variable (d n j : ℕ)

theorem recD (k : ℕ) : ((k:ℝ)+1) * D d n (k+1) =
    (eig d k - eig d n) * D d n k := by
  rw [D]
  field_simp

theorem stop {k : ℕ} (h : n < k) : D d n k = 0 :=
  endpoint_zero d n _ (recD d n) h

def term (k : ℕ) (x : ℝ) := D d n (j+k) / k.factorial * x^k
def J (x : ℝ) := ∑ k ∈ range (n+1), term d n j k x

theorem at_zero : J d n j 0 = D d n j := by
  unfold J
  rw [sum_range_succ']
  simp [term]

theorem step (k : ℕ) (x : ℝ) :
    HasDerivAt (term d n j (k+1)) (term d n (j+1) k x) x := by
  unfold term
  convert ((hasDerivAt_pow (k+1) x).const_mul
    (D d n (j+(k+1)) / ((k+1).factorial:ℝ))) using 1
  rw [Nat.factorial_succ, show j+(k+1) = j+1+k by omega]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  field_simp

theorem diff (x : ℝ) : HasDerivAt (J d n j) (J d n (j+1) x) x := by
  have e : J d n j = fun t => (∑ k ∈ range n, term d n j (k+1) t) + D d n j := by
    funext t
    unfold J
    rw [sum_range_succ']
    simp [term]
  rw [e, J, sum_range_succ]
  have z : term d n (j+1) n x = 0 := by
    unfold term
    rw [stop d n (by omega : n < j+1+n), zero_div, zero_mul]
  rw [z, add_zero]
  exact (HasDerivAt.fun_sum (u := range n) (fun k _ => step d n j k x)).add_const _

theorem shift (w : ℕ → ℝ) (x : ℝ) :
    x * (∑ k ∈ range (n+1), w k * term d n (j+1) k x) =
      ∑ k ∈ range (n+1), (k:ℝ) * w (k-1) * term d n j k x := by
  rw [sum_range_succ, sum_range_succ' (fun k => (k:ℝ) * w (k-1) * term d n j k x)]
  have z : term d n (j+1) n x = 0 := by
    unfold term
    rw [stop d n (by omega : n < j+1+n), zero_div, zero_mul]
  simp only [z, mul_zero, add_zero, Nat.cast_zero, zero_mul, mul_sum]
  apply sum_congr rfl
  intro k _
  unfold term
  rw [Nat.factorial_succ, show j+(k+1) = j+1+k by omega, pow_succ]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  field_simp

theorem euler (x : ℝ) :
    x * J d n (j+1) x = ∑ k ∈ range (n+1), (k:ℝ) * term d n j k x := by
  simpa [J] using shift d n j (fun _ => 1) x

theorem ode (x : ℝ) :
    x*(1-x)*J d n (j+2) x + (1+j-((d:ℝ)+2*j)*x)*J d n (j+1) x +
    (eig d n - eig d j)*J d n j x = 0 := by
  have h := shift d n j (fun k => (k:ℝ)) x
  rw [← euler d n (j+1)] at h
  rw [show x*(1-x)*J d n (j+2) x + (1+j-((d:ℝ)+2*j)*x)*J d n (j+1) x =
    x*J d n (j+2) x - x*(x*J d n (j+2) x) + (1+(j:ℝ))*J d n (j+1) x -
    ((d:ℝ)+2*j)*(x*J d n (j+1) x) by ring]
  rw [h, euler d n (j+1), euler d n j]
  unfold J
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro k _
  have eq : (k:ℝ) * ((k-1:ℕ):ℝ) = (k:ℝ)*(k-1:ℝ) := by
    cases k <;> simp
  have a := recD d n (j+k)
  unfold eig at *
  push_cast at a
  unfold term
  rw [show j+1+k = j+k+1 by omega]
  linear_combination (x^k / (k.factorial:ℝ)) * a -
    (D d n (j+k) / (k.factorial:ℝ) * x^k) * eq
end PaperOne.Radial
end
end

section
-- Energy
open Set Filter Topology
noncomputable section
namespace PaperOne.Radial

/-- A nonsingular weighted energy in the overlap coordinate itself. -/
theorem weighted {u v w : ℝ → ℝ} {L a b : ℝ}
    (hL : 0 < L) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (du : ∀ x, HasDerivAt u (v x) x) (dv : ∀ x, HasDerivAt v (w x) x)
    (eq : ∀ x, x*(1-x)*w x + (a-b*x)*v x + L*u x = 0)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) :
    |u x| ≤ Real.exp b * |u 0| := by
  let F := fun t => Real.exp (-(4*b*t)) * (L * u t ^ 2 + t*(1-t)*v t ^ 2)
  have der (t : ℝ) : HasDerivAt F
      (Real.exp (-(4*b*t)) * ((1-2*t-2*(a-b*t)-4*b*t*(1-t))*v t ^ 2 -
        4*b*L*u t ^ 2)) t := by
    have idt := hasDerivAt_id' t
    have h := ((idt.const_mul (4*b)).neg.exp.mul
      ((((du t).pow 2).const_mul L).add
        ((idt.mul (idt.const_sub 1)).mul ((dv t).pow 2))))
    convert h using 1
    simp only [Pi.mul_apply, Pi.neg_apply, Pi.add_apply, Pi.pow_apply, mul_one, Nat.reduceSub, pow_one]
    push_cast
    linear_combination -2 * Real.exp (-(4*b*t)) * v t * eq t
  have anti : AntitoneOn F (Icc 0 (1/2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr (fun t => (der t).continuousAt)).continuousOn
    · exact fun t _ => (der t).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(der t).deriv]
    have h1 : 1-2*t-2*(a-b*t)-4*b*t*(1-t) ≤ 0 := by
      nlinarith [ht.1, mul_nonneg (mul_nonneg hb ht.1.le)
        (show 0 ≤ 1-2*t by linarith [ht.2])]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)).trans (by positivity)))
  have h := anti (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1
  simp only [F, mul_zero, zero_mul, add_zero, Real.exp_zero, Real.exp_neg] at h
  have he := (inv_mul_le_iff₀ (Real.exp_pos _)).mp h
  have hle := Real.exp_le_exp.mpr (show 4*b*x ≤ b+b by nlinarith [hx.2])
  rw [Real.exp_add] at hle
  have hs : |u x|^2 ≤ (Real.exp b * |u 0|)^2 := by
    rw [mul_pow, sq_abs, sq_abs]
    apply (mul_le_mul_iff_right₀ hL).mp
    have ht : 0 ≤ x*(1-x)*v x^2 :=
      mul_nonneg (mul_nonneg hx.1 (by linarith [hx.2])) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ L*u 0^2 by positivity)]
  nlinarith [abs_nonneg (u x), mul_nonneg (Real.exp_pos b).le (abs_nonneg (u 0))]

theorem bound (d n j : ℕ) (hd : 4 ≤ d) {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) :
    |J d n j x| ≤ Real.exp ((d:ℝ)+2*j) * |D d n j| := by
  rw [← at_zero]
  by_cases hj : j < n
  · have e : 0 < eig d n - eig d j := by
      have hh : (j:ℝ) < n := by exact_mod_cast hj
      have h4 : (4:ℝ) ≤ d := by exact_mod_cast hd
      unfold eig
      nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < (n:ℝ)+j+d-1 by linarith)]
    exact weighted e (by simp : (1:ℝ) ≤ 1+j) (by positivity : 0 ≤ (d:ℝ)+2*j)
      (diff d n j) (diff d n (j+1)) (ode d n j) hx
  have same (t : ℝ) : J d n j t = D d n j := by
    unfold J
    rw [Finset.sum_range_succ']
    have h : ∀ k, term d n j (k+1) t = 0 := fun k => by
      unfold term
      rw [stop d n (by omega : n < j+(k+1)), zero_div, zero_mul]
    simp [h, show term d n j 0 t = D d n j by simp [term]]
  rw [same, same]
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))
end PaperOne.Radial
end
end

section
-- Scale
open Set Filter Topology
noncomputable section
namespace PaperOne.Radial

variable (d n j : ℕ)

theorem Dscale (hd : 4 ≤ d) :
    |D d n j| * ((n:ℝ)+1)^(d-2) ≤
    ((d-2).factorial:ℝ) * (d:ℝ)^j * ((n:ℝ)+1)^(2*j) := by
  induction j with
  | zero =>
    have h := Nat.pow_succ_le_ascFactorial (n+1) (d-2)
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at h
    have hc : 0 < ((n+(d-2)).choose (d-2):ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : d-2 ≤ n+(d-2))
    rw [D, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hc,
      div_mul_eq_mul_div, one_mul, pow_zero, mul_one, mul_zero, pow_zero, mul_one]
    exact (div_le_iff₀ hc).mpr (by exact_mod_cast h)
  | succ j ih =>
    by_cases hj : j < n
    · have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj.le
      have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
      have he : |eig d j - eig d n| ≤ (d:ℝ)*((n:ℝ)+1)^2 := by
        unfold eig
        rw [abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (n:ℝ)+j+d-1 by linarith)])]
        nlinarith [show 0 ≤ (j:ℝ)*(j+d-1) from mul_nonneg (by positivity) (by linarith),
          mul_nonneg (show 0 ≤ (d:ℝ)-1 by linarith) (sq_nonneg (n:ℝ))]
      rw [D, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (j:ℝ)+1)]
      calc
        _ ≤ (|eig d j - eig d n| * |D d n j|) * ((n:ℝ)+1)^(d-2) :=
          mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by simp)) (by positivity)
        _ = |eig d j - eig d n| * (|D d n j| * ((n:ℝ)+1)^(d-2)) := by ring
        _ ≤ _ := by
          refine (mul_le_mul he ih (by positivity) (by positivity)).trans ?_
          rw [Nat.mul_succ, pow_add, pow_succ (d:ℝ)]
          exact le_of_eq (by ring)
    · rw [stop d n (by omega : n < j+1), abs_zero, zero_mul]
      positivity

def K (d j : ℕ) := Real.exp ((d:ℝ)+2*j) * ((d-2).factorial:ℝ) * (d:ℝ)^j

theorem Kpos : 0 ≤ K d j := by unfold K; positivity

theorem scaled (hd : 4 ≤ d) {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) :
    |J d n j x| * ((n:ℝ)+1)^(d-2) ≤ K d j * ((n:ℝ)+1)^(2*j) := by
  refine (mul_le_mul_of_nonneg_right (bound d n j hd hx) (by positivity)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (Dscale d n j hd) (Real.exp_pos _).le).trans
    (le_of_eq (by unfold K; ring))

theorem uniform (hd : 4 ≤ d) (hj : 2*j ≤ d-2) {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) :
    |J d n j x| ≤ K d j := by
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < ((n:ℝ)+1)^(d-2))).mp
  exact (scaled d n j hd hx).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) hj) (Kpos d j))

theorem half (hd : 4 ≤ d) (hj : d-2 = 2*j+1) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/2)) :
    |J d n j x - J d n j 0| ≤ (2*K d j + K d (j+1))*x^((1:ℝ)/2) := by
  let z := (n:ℝ)+1
  have hz : 0 < z := by unfold z; positivity
  have h0 := hx.1
  have hk := Kpos d j
  have hk' := Kpos d (j+1)
  rw [← Real.sqrt_eq_rpow]
  by_cases hs : 1 ≤ z * Real.sqrt x
  · have small (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) :
        |J d n j t| ≤ K d j * Real.sqrt x := by
      have h := scaled d n j hd ht
      rw [hj, pow_succ, mul_comm (_ ^ (2*j)), ← mul_assoc] at h
      have hh := (mul_le_mul_iff_left₀ (by positivity : 0 < z^(2*j))).mp h
      apply (mul_le_mul_iff_left₀ hz).mp
      exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hs hk])
    exact (abs_sub _ _).trans (by
      have h := small x ⟨hx.1.le,hx.2⟩
      have h' := small 0 ⟨le_rfl, by norm_num⟩
      nlinarith [mul_nonneg hk' (Real.sqrt_nonneg x)])
  · obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope (J d n j) (J d n (j+1)) h0
      (continuous_iff_continuousAt.mpr (fun t => (diff d n j t).continuousAt)).continuousOn
      (fun t _ => diff d n j t)
    have h := scaled d n (j+1) hd ⟨ht.1.le,ht.2.le.trans hx.2⟩
    rw [show 2*(j+1) = d-2+1 by omega, pow_succ, mul_comm (_ ^ (d-2)), ← mul_assoc] at h
    have hh := (mul_le_mul_iff_left₀ (by positivity : 0 < z^(d-2))).mp h
    rw [sub_zero] at e
    rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0] at hh
    refine hh.trans ?_
    calc
      _ = K d (j+1)*(z*Real.sqrt x)*Real.sqrt x := by
        rw [mul_assoc _ (z*_ ) _, mul_assoc z, Real.mul_self_sqrt h0.le]; unfold z; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg x)
end PaperOne.Radial
end
end

section
-- Series
open Set Filter Topology
noncomputable section
namespace PaperOne.Radial
variable {d j : ℕ} {c : ℕ → ℝ}

def sumJ (d j : ℕ) (c : ℕ → ℝ) (t : ℝ) := ∑' n, c n * J d n j t

theorem summ (hd : 4 ≤ d) (hj : 2*j ≤ d-2) (hs : Summable fun n => |c n|)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) : Summable fun n => c n * J d n j x := by
  refine Summable.of_norm_bounded (hs.mul_right (K d j)) ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (uniform d n j hd hj hx) (abs_nonneg _)

theorem cont (hd : 4 ≤ d) (hj : 2*j ≤ d-2) (hs : Summable fun n => |c n|) :
    ContinuousOn (sumJ d j c) (Icc 0 (1/2)) := by
  intro x _
  refine tendsto_tsum_of_dominated_convergence
    (f := fun t n => c n * J d n j t) (g := fun n => c n * J d n j x)
    (hs.mul_right (K d j)) (fun n =>
      ((diff d n j x).const_mul (c n)).continuousAt.continuousWithinAt) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  intro n
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (uniform d n j hd hj hy) (abs_nonneg _)

theorem lip (hd : 4 ≤ d) (hj : 2*(j+1) ≤ d-2) (n : ℕ)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) (hy : y ∈ Icc (0:ℝ) (1/2)) :
    |J d n j y - J d n j x| ≤ K d (j+1) * |y-x| := by
  simp only [← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (diff d n j t).differentiableAt) _ (convex_Icc _ _) hx hy
  intro t ht
  rw [(diff d n j t).deriv, Real.norm_eq_abs]
  exact uniform d n (j+1) hd hj ht

theorem deriv_sum (hd : 4 ≤ d) (hj : 2*(j+1) ≤ d-2) (hs : Summable fun n => |c n|)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (1/2)) :
    HasDerivAt (sumJ d j c) (sumJ d (j+1) c x) x := by
  have xm : x ∈ Icc (0:ℝ) (1/2) := ⟨hx.1.le,hx.2.le⟩
  have near : ∀ᶠ t in 𝓝[≠] (0:ℝ), x+t ∈ Icc (0:ℝ) (1/2) := by
    have h : Tendsto (fun t : ℝ => x+t) (𝓝[≠] 0) (𝓝 x) := by
      simpa using (show Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).const_add x
    exact h.eventually (Icc_mem_nhds hx.1 hx.2)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun t n => t⁻¹ • (c n * J d n j (x+t) - c n * J d n j x))
    (g := fun n => c n * J d n (j+1) x)
    (𝓕 := 𝓝[≠] (0:ℝ)) (hs.mul_right (K d (j+1)))
    (fun n => ((diff d n j x).const_mul (c n)).tendsto_slope_zero) (by
      filter_upwards [near, self_mem_nhdsWithin] with t ht hn
      intro n
      have ht0 : 0 < |t| := abs_pos.mpr hn
      simp only [smul_eq_mul, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_inv]
      rw [inv_mul_le_iff₀ ht0]
      have hh := lip hd hj n xm ht
      rw [add_sub_cancel_left] at hh
      exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans (le_of_eq (by ring)))
  refine h.congr' ?_
  filter_upwards [near] with t ht
  unfold sumJ
  simp only [smul_eq_mul]
  rw [tsum_mul_left, (summ hd (by omega : 2*j ≤ d-2) hs ht).tsum_sub
    (summ hd (by omega : 2*j ≤ d-2) hs xm)]

theorem slope (hd : 4 ≤ d) (hs : Summable fun n => |c n|)
    (hz : sumJ d 0 c 0 = 0) (h1 : sumJ d 1 c 0 = 0) (t : ℕ → ℝ)
    (ht : ∀ n, t n ∈ Ioc (0:ℝ) (1/2)) (hl : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => sumJ d 0 c (t n) / t n) atTop (𝓝 0) := by
  apply critical_slope c (fun k => J d k 0 0) (fun k => J d k 1 0)
    (fun n k => J d k 0 (t n)) t hs
    (summ hd (by omega) hs ⟨le_rfl, by norm_num⟩)
    (fun n => summ hd (by omega) hs ⟨(ht n).1.le,(ht n).2⟩) hz h1 _ (C := K d 1)
  · intro n k
    rw [abs_div, div_le_iff₀ (abs_pos.mpr (ht n).1.ne')]
    simpa using lip hd (by omega : 2*(0+1) ≤ d-2) k ⟨le_rfl, by norm_num⟩
      ⟨(ht n).1.le,(ht n).2⟩
  · intro k
    have hh : Tendsto t atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall fun n => (ht n).1.ne'⟩
    simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul] using
      (diff d k 0 0).tendsto_slope_zero.comp hh
end PaperOne.Radial
end
end

section
-- Decay
open Set Filter Topology
noncomputable section
namespace PaperOne.Radial

def cancels (d : ℕ) (c : ℕ → ℝ) := ∀ j, 2*j ≤ d-2 → sumJ d j c 0 = 0

theorem decay_aux (d k j : ℕ) (hd : 4 ≤ d) (hk : 2*j+k = d-2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℕ → ℝ) (M : ℝ), 0 ≤ M →
      Summable (fun n => |c n|) → (∑' n, |c n|) ≤ M → cancels d c →
      ∀ x ∈ Ioc (0:ℝ) (1/2), |sumJ d j c x| ≤ M * (C * x^((k:ℝ)/2)) := by
  induction k using Nat.strong_induction_on generalizing j with
  | h k ih =>
    rcases k with _|_|k
    · refine ⟨K d j, Kpos _ _, ?_⟩
      intro c M _ hs hm _ x hx
      simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
      exact paired_remainder c (fun n => J d n j x) (Kpos d j) hs hm
        (fun n => uniform d n j hd (by omega) ⟨hx.1.le,hx.2⟩)
    · have h1 := Kpos d j
      have h2 := Kpos d (j+1)
      refine ⟨2*K d j + K d (j+1), by positivity, ?_⟩
      intro c M _ hs hm hz x hx
      have hj : 2*j ≤ d-2 := by omega
      rw [← sub_zero (sumJ d j c x), ← hz j hj]
      unfold sumJ
      rw [← (summ hd hj hs ⟨hx.1.le,hx.2⟩).tsum_sub
        (summ hd hj hs ⟨le_rfl, by norm_num⟩)]
      simp only [← mul_sub, zero_add, Nat.cast_one]
      have hx0 := hx.1
      exact paired_remainder c (fun n => J d n j x - J d n j 0)
        (by positivity) hs hm (fun n => half d n j hd (by omega) hx)
    · obtain ⟨C,hC,h⟩ := ih k (by omega) (j+1) (by omega)
      refine ⟨C,hC,?_⟩
      intro c M hM hs hm hz x hx
      have hc := (cont hd (by omega : 2*j ≤ d-2) hs).mono
        (Icc_subset_Icc le_rfl hx.2)
      obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope (sumJ d j c) (sumJ d (j+1) c) hx.1 hc
        (fun _ ht => deriv_sum hd (by omega) hs ⟨ht.1,ht.2.trans_le hx.2⟩)
      have he := h c M hM hs hm hz t ⟨ht.1,ht.2.le.trans hx.2⟩
      rw [e, hz j (by omega), sub_zero, sub_zero, abs_div, abs_of_pos hx.1,
          div_le_iff₀ hx.1] at he
      refine he.trans ?_
      rw [show ((k.succ.succ:ℕ):ℝ)/2 = (k:ℝ)/2+1 by push_cast; ring,
        Real.rpow_add_one hx.1.ne', ← mul_assoc C, ← mul_assoc M _ x]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2.le (by positivity : (0:ℝ) ≤ (k:ℝ)/2)) hC)
        hM) hx.1.le

theorem decay (d : ℕ) (hd : 4 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℕ → ℝ) (M : ℝ), 0 ≤ M →
      Summable (fun n => |c n|) → (∑' n, |c n|) ≤ M → cancels d c →
      ∀ x ∈ Ioc (0:ℝ) (1/2), |sumJ d 0 c x| ≤ M * (C * x^(((d:ℝ)-2)/2)) := by
  simpa [Nat.cast_sub (by omega : 2 ≤ d)] using decay_aux d (d-2) 0 hd (by omega)
end PaperOne.Radial
end
end

section
-- Bridge
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace PaperOne.Radial

/-- Only the positive-order Laplacian pairings need an independent
locality argument. Order zero comes from the observed zero. -/
def localMoments (d : ℕ) (c : ℕ → ℝ) :=
  ∀ r : ℕ, 0 < r → 2*r ≤ d-2 →
    HasSum (fun n => c n * D d n 0 * (eig d n)^r) 0

theorem cancel_of_moments {d : ℕ} (hd : 4 ≤ d) {c : ℕ → ℝ}
    (hs : Summable fun n => |c n|) (hz : sumJ d 0 c 0 = 0)
    (hm : localMoments d c) : cancels d c := by
  have h (j r : ℕ) (hj : 2*(j+r) ≤ d-2) :
      HasSum (fun n => c n * D d n j * (eig d n)^r) 0 := by
    induction j generalizing r with
    | zero =>
      cases r with
      | zero =>
        have h0 := (summ hd (by omega : 2*0 ≤ d-2) hs ⟨le_rfl, by norm_num⟩).hasSum
        unfold sumJ at hz
        rw [hz] at h0
        simpa [at_zero] using h0
      | succ r => exact hm _ (by omega) (by omega)
    | succ j ih =>
      have h0 := ih r (by omega)
      have h1 := ih (r+1) (by omega)
      have h2 := (((h0.mul_left (eig d j)).sub h1).mul_left ((j:ℝ)+1)⁻¹)
      rw [mul_zero, sub_zero, mul_zero] at h2
      refine h2.congr_fun ?_
      intro n
      rw [D, pow_succ]
      ring
  intro j hj
  have hh := (h j 0 (by omega)).tsum_eq
  simpa [sumJ, at_zero] using hh

variable {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    {μ : Measure Ω} {ν : Measure G} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d : ℕ}

/-- Conditional interface: an actual orbit expansion and locality,
with no Taylor, decay or little-o hypotheses. -/
theorem spectral_converse (hd : 4 ≤ d) (P : Binary μ (@born d))
    (x z : G → Pure d) (hx : Measurable x) (hz : Measurable z)
    (ho : ∀ g, ⟪(x g).val,(z g).val⟫_ℂ = 0)
    (u : G → ℂ) (hu : ∀ g, ‖u g‖ = 1) (hm : Measurable u)
    (t : ℕ → ℝ) (h0 : t 0 = 0) (ht : ∀ n, t n ∈ Icc (0:ℝ) 1)
    (hp : ∀ n, t (n+1) ∈ Ioc (0:ℝ) (1/2))
    (hl : Tendsto (fun n => t (n+1)) atTop (𝓝 0))
    (spectral : ∀ A B : Pure d → ℝ, Measurable A → Measurable B →
      (∀ a, A a ∈ Icc (0:ℝ) 1) → (∀ b, B b ∈ Icc (0:ℝ) 1) →
      let f := fun n => ∫ g, A (x g) * B (rotate (u g) (hu g) (tilt (x g) (z g) (ho g) (t n) (ht n))) ∂ν
      f 0 = 0 → ∃ c : ℕ → ℝ, Summable (fun k => |c k|) ∧
        (∑' k, |c k|) ≤ Real.sqrt (∫ g, A (x g) ∂ν) ∧
        (∀ n, f n = sumJ d 0 c (t n)) ∧ localMoments d c) :
    (¬ Integrable (fun w => (P.L w : ℝ) ^ (1/((d:ℝ)-2))) μ) ∧
    ∀ b : ℝ, 1/((d:ℝ)-2) < b → ¬ Tail μ P.L b := by
  obtain ⟨C,hC,dec⟩ := decay d hd
  apply qudit_converse (ν := ν) hd P x z hx hz ho u hu hm t h0 ht (fun n => (hp n).1) hC
  intro A B ha hb ra rb f hf
  obtain ⟨c,hs,hbnd,he,hlocal⟩ := spectral A B ha hb ra rb hf
  have hz0 : sumJ d 0 c 0 = 0 := by rw [← h0, ← he 0, h0]; exact hf
  have hc := cancel_of_moments hd hs hz0 hlocal
  constructor
  · intro n
    rw [show f (n+1) = _ from he (n+1)]
    exact (le_abs_self _).trans (dec c _ (Real.sqrt_nonneg _) hs hbnd hc _ (hp n))
  · exact (slope hd hs hz0 (hc 1 (by omega)) _ hp hl).congr'
      (Eventually.of_forall fun n => congrArg (fun a => a / t (n+1)) (he (n+1)).symm)
end PaperOne.Radial
end
end

section
-- Decoder
open MeasureTheory Finset
open Set (Icc Icc_subset_Icc)
noncomputable section
namespace PaperOne.Compress
variable {I : Type*} [Fintype I] [DecidableEq I] {H : ℕ}

def weight (_F : I → Fin H) : ℝ := ∏ _j : I, (1:ℝ) / H

theorem weight_total (hh : 1 ≤ H) :
    (∑ F : I → Fin H, weight F) = 1 := by
  have hp : (0:ℝ) < H := by exact_mod_cast hh
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : I) (_ : Fin H) => (1:ℝ)/H)]
  simp [hp.ne']

def accept (F : I → Fin H) (T : Finset I) (b : Fin H) : ℝ :=
  if b ∈ T.image F then 0 else (2 * (1-1/(H:ℝ))^T.card)⁻¹

omit [Fintype I] [DecidableEq I] in
theorem legal (hh : 1 ≤ H) (F : I → Fin H) (T : Finset I) (b : Fin H)
    (ht : 3*T.card ≤ H) : accept F T b ∈ Icc (0:ℝ) 1 := by
  have h := hash_unbiased (by norm_num : (0:ℝ) < 1) (hash_miss H T.card hh ht) (q := 0)
  unfold accept
  split
  · simp
  · exact ⟨h.1,h.2.1⟩

theorem table_hit (i : I) (T : Finset I) (hi : i ∉ T) (F : I → Fin H) (b : Fin H) :
    (∏ j, hit i T b j (F j)) =
      if F i = b then (if b ∈ T.image F then 0 else weight F) else 0 := by
  by_cases h : F i = b
  · rw [ite_eq_left h]
    split
    next he =>
      obtain ⟨j,hj,hb⟩ := Finset.mem_image.mp he
      have hne : j ≠ i := by rintro rfl; contradiction
      exact prod_eq_zero (mem_univ j) (by simp [hit,hne,hj,hb])
    next he =>
      unfold weight
      apply prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j; simp [hit,h]
      by_cases hjt : j ∈ T
      · have hb : F j ≠ b := fun e => he (mem_image.mpr ⟨j,hjt,e⟩)
        simp [hit,hj,hjt,hb]
      · simp [hit,hj,hjt]
  · rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ i) (by simp [hit,h])

theorem avg (hh : 1 ≤ H) (i : I) (T : Finset I) (ht : 3*T.card ≤ H) :
    (∑ F : I → Fin H, weight F * accept F T (F i)) =
      if i ∈ T then 0 else 1/2 := by
  by_cases hi : i ∈ T
  · rw [ite_eq_left hi]; apply sum_eq_zero; intro F _; rw [accept, ite_eq_left (Finset.mem_image_of_mem F hi), mul_zero]
  rw [ite_eq_right hi]
  have eq := table_miss hh i T hi
  rw [sum_comm] at eq
  simp_rw [table_hit i T hi] at eq
  simp only [sum_ite_eq, mem_univ, ite_true] at eq
  have hp : 0 < (1-1/(H:ℝ))^T.card := by linarith [hash_miss H T.card hh ht]
  calc
    _ = (∑ F : I → Fin H, if F i ∈ T.image F then 0 else weight F) *
        (2 * (1-1/(H:ℝ))^T.card)⁻¹ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro F _
      unfold accept
      split <;> simp
    _ = _ := by rw [eq, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_div, one_mul]

def dark (q : I → ℝ) (b u : ℝ) : Finset I := univ.filter (fun i => u < 1-q i/b)

omit [DecidableEq I] in
theorem sparse (q : I → ℝ) {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u)
    (hs : 3*(univ.filter (fun i => q i ≠ b)).card ≤ H) :
    3*(dark q b u).card ≤ H := by
  apply le_trans _ hs
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  simp only [dark, mem_filter, mem_univ, true_and] at *
  intro he
  rw [he, div_self hb.ne', sub_self] at hi
  exact hu.not_gt hi

theorem exact_hash (q : I → ℝ) (i : I) {b : ℝ} (hb : 0 < b)
    (hq : q i ∈ Icc (0:ℝ) b) (hh : 1 ≤ H)
    (hs : 3*(univ.filter (fun j => q j ≠ b)).card ≤ H) :
    (∫ u in Icc (0:ℝ) 1, ∑ F : I → Fin H,
      weight F * (2*b * accept F (dark q b u) (F i))) = q i := by
  have h0 : 0 ≤ 1-q i/b := sub_nonneg.mpr ((div_le_one hb).mpr hq.2)
  have e : (∫ u in Icc (0:ℝ) 1, ∑ F : I → Fin H,
      weight F * (2*b * accept F (dark q b u) (F i))) =
      ∫ u in Icc (0:ℝ) 1, (Icc (1-q i/b) 1).indicator (fun _ => b) u := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    simp_rw [mul_left_comm (weight _) (2*b), ← mul_sum]
    rw [avg hh i _ (sparse q hb hu.1 hs)]
    simp only [dark, mem_filter, mem_univ, true_and, Set.indicator, Set.mem_Icc, hu.2, and_true]
    split_ifs <;> linarith
  rw [e, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (Icc_subset_Icc h0 le_rfl), setIntegral_const,
    threshold hq.1 hb hq.2, smul_eq_mul, div_mul_cancel₀ _ hb.ne']
end PaperOne.Compress
end
end

section
-- Mixture
open MeasureTheory Filter Topology Finset
noncomputable section
namespace PaperOne.Compress

/-- Nonreference probability for one label after the receiver uses its own
threshold and the public table. The sender's label is a bucket. -/
def decoded {I : Type*} [Fintype I] [DecidableEq I] (H : ℕ) (q : I → ℝ) (b : ℝ) (i : I) :=
  ∫ u in Set.Icc (0:ℝ) 1, ∑ F : I → Fin H,
    weight F * (2*b * accept F (dark q b u) (F i))

/-- The control types can grow with the level. No identification or padding
of child and parent indices is needed. The increment law is the actual
average over hash tables and the receiver threshold for a fixed outcome. -/
theorem decoded_mixture {I : ℕ → Type*} [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)]
    (v f : ∀ r, I r → ℝ) (W : ∀ r, I (r+1) → I r → ℝ)
    (H : ℕ → ℕ) (p b : ℕ → ℝ) (q : ∀ r, I (r+1) → ℝ)
    (hv : ∀ r i, 0 ≤ v r i)
    (compat : ∀ r i, v r i = ∑ j, v (r+1) j * W r j i)
    (hp : ∀ r, 0 ≤ p r) (hb : ∀ r, 0 < b r)
    (hq : ∀ r i, q r i ∈ Set.Icc (0:ℝ) (b r))
    (inc : ∀ r j, p r * q r j = f (r+1) j - ∑ i, W r j i * f r i)
    (hh : ∀ r, 1 ≤ H r)
    (hs : ∀ r, 3*(univ.filter (fun j => q r j ≠ b r)).card ≤ H r)
    {a : ℝ} (he : Tendsto (fun r => ∑ i, v r i * f r i) atTop (𝓝 a)) :
    HasSum (fun r => p r * ∑ j, v (r+1) j * decoded (H r) (q r) (b r) j)
      (a - ∑ i, v 0 i * f 0 i) := by
  have e (r) (j : I (r+1)) : decoded (H r) (q r) (b r) j = q r j :=
    exact_hash _ j (hb r) (hq r j) (hh r) (hs r)
  simp_rw [e]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun r => mul_nonneg (hp r)
    (sum_nonneg (fun j _ => mul_nonneg (hv _ j) (hq r j).1))) _).mpr
  have step (r : ℕ) : p r * ∑ j, v (r+1) j * q r j =
      (∑ j, v (r+1) j * f (r+1) j) - ∑ i, v r i * f r i := by
    rw [mul_sum]
    simp_rw [mul_left_comm (p r) (v (r+1) _), inc r, mul_sub, sum_sub_distrib,
      transport (v r) (v (r+1)) (W r) (compat r) (f r)]
  simp_rw [step]
  have tel (N : ℕ) := sum_range_sub (fun r => ∑ i, v r i * f r i) N
  simp_rw [tel]
  exact he.sub_const _
end PaperOne.Compress
end
end

section
-- Seed
open MeasureTheory Filter Topology Finset
noncomputable section
namespace PaperOne.Public

def mass (a : ℝ) : ℕ → ℝ
  | 0 => 1-a
  | r+1 => (3*a/4)*(1/4:ℝ)^r

theorem pos {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (r : ℕ) : 0 ≤ mass a r := by
  cases r with
  | zero => exact sub_nonneg.mpr ha.2
  | succ r => have h := ha.1; rw [mass]; positivity

theorem total (a : ℝ) : HasSum (mass a) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [mass, show (3*a/4) * (1-(4:ℝ)⁻¹)⁻¹ = a by ring] using
    (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left (3*a/4)

theorem initial (a : ℝ) (n : ℕ) :
    ∑ r ∈ range (n+1), mass a r = 1-a/4^n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [sum_range_succ, ih, mass, div_pow, one_pow, pow_succ]
    ring

structure Seed (T : ℕ → Type) where
  level : ℕ
  table : T level

variable {T : ℕ → Type} [∀ n, Fintype (T n)]
instance (T : ℕ → Type) : MeasurableSpace (Seed T) := ⊤
instance (T : ℕ → Type) : MeasurableSingletonClass (Seed T) := ⟨fun _ => trivial⟩
instance : Countable (Seed T) :=
  Function.Surjective.countable (f := fun p : Sigma T => (⟨p.1,p.2⟩ : Seed T))
    (fun ⟨r,t⟩ => ⟨⟨r,t⟩,rfl⟩)
structure Law (T : ℕ → Type) [∀ n, Fintype (T n)] where
  a : ℝ
  ha : a ∈ Set.Icc (0:ℝ) 1
  w : ∀ r, T r → ℝ
  hw : ∀ r i, 0 ≤ w r i
  norm : ∀ r, ∑ i, w r i = 1

namespace Law
variable (p : Law T)

def row (r : ℕ) (i : T r) : Measure (Seed T) :=
  ENNReal.ofReal (mass p.a r * p.w r i) • Measure.dirac ⟨r,i⟩

def law : Measure (Seed T) := Measure.sum fun r => Measure.sum (p.row r)

theorem row_mass (r : ℕ) :
    ∑ i, ENNReal.ofReal (mass p.a r * p.w r i) = ENNReal.ofReal (mass p.a r) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (pos p.ha r) (p.hw r i)),
    ← mul_sum, p.norm, mul_one]

instance prob : IsProbabilityMeasure p.law := by
  constructor
  rw [law, Measure.sum_apply_of_countable]
  simp only [Measure.sum_apply_of_countable, tsum_fintype, row, Measure.smul_apply,
    Measure.dirac_apply, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  simp_rw [p.row_mass]
  rw [← ENNReal.ofReal_tsum_of_nonneg (pos p.ha) (total p.a).summable, (total p.a).tsum_eq,
    ENNReal.ofReal_one]
theorem tail (n : ℕ) :
    p.law {s | n < s.level} = ENNReal.ofReal (p.a / 4^n) := by
  let E : Set (Seed T) := {s | s.level ≤ n}
  have h : {s : Seed T | n < s.level} = Eᶜ := by ext; simp [E]
  rw [h, measure_compl (by trivial) (measure_ne_top _ _), measure_univ]
  have he (r : ℕ) : (Measure.sum (p.row r)) E =
      if r ≤ n then ENNReal.ofReal (mass p.a r) else 0 := by
    rw [Measure.sum_apply_of_countable, tsum_fintype]
    by_cases hr : r ≤ n
    · simpa [row, Measure.smul_apply, Measure.dirac_apply, E, hr] using p.row_mass r
    · simp [row, Measure.smul_apply, E, hr]
  rw [law, Measure.sum_apply_of_countable]
  simp_rw [he]
  rw [tsum_eq_sum (s := range (n+1)) (by
    intro b hb
    rw [ite_eq_right (by simp at hb; omega : ¬ b ≤ n)])]
  rw [sum_congr (s₂ := range (n+1)) (g := fun r => ENNReal.ofReal (mass p.a r)) rfl
    (fun r hr => ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hr))),
    ← ENNReal.ofReal_sum_of_nonneg (fun r _ => pos p.ha r), initial]
  have hle : p.a / 4^n ≤ 1 := (div_le_one (by positivity)).mpr
    (p.ha.2.trans (one_le_pow₀ (by norm_num)))
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hle), sub_sub_cancel]

theorem expectation (f : Seed T → ℝ) (hf : ∀ s, f s ∈ Set.Icc (0:ℝ) 1) :
    ∫ s, f s ∂p.law =
      ∑' r, mass p.a r * ∑ i, p.w r i * f ⟨r,i⟩ := by
  have hi : Integrable f p.law := bounded_integrable (measurable_of_countable f) hf
  rw [law, integral_sum_measure hi]
  apply tsum_congr
  intro r
  have hh := hi.mono_measure (Measure.le_sum (fun n => Measure.sum (p.row n)) r)
  rw [integral_sum_measure hh, tsum_fintype, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [row, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (mul_nonneg (pos p.ha r) (p.hw r i)), smul_eq_mul, mul_assoc]

theorem cost {d : ℕ} (hd : 4 ≤ d) (L : ℕ → ℕ) {A : ℝ} (ha : 1 ≤ A)
    (h : ∀ r, (L r:ℝ) ≤ A * ((4:ℝ)^((d:ℝ)-2))^r) :
    Tail p.law (fun s => L s.level) (1/((d:ℝ)-2)) :=
  level_bound hd _ Seed.level ha p.ha.1 (fun s => h s.level) (fun n => (p.tail n).le)
end Law
end PaperOne.Public
end
end

section
-- Kernel
open MeasureTheory Finset
open Set (Icc)
noncomputable section
namespace PaperOne.Compress
variable {I : Type} [Fintype I] [DecidableEq I] {H : ℕ}

theorem select {X : Type*} [MeasurableSpace X] (f : X → Finset I)
    (h : ∀ i, MeasurableSet {x | i ∈ f x}) (g : Finset I → ℝ) :
    Measurable fun x => g (f x) := by
  let : MeasurableSpace (Finset I) := ⊤
  let : MeasurableSingletonClass (Finset I) := ⟨fun _ => trivial⟩
  apply (measurable_of_countable g).comp
  apply measurable_to_countable'
  intro s
  have e : f ⁻¹' {s} = ⋂ i, {x | i ∈ f x ↔ i ∈ s} := by
    ext x
    simp [Finset.ext_iff]
  rw [e]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ s
  · simpa [hi] using h i
  · simpa [hi, Set.compl_ofPred] using (h i).compl

def raw (F : I → Fin H) (k : Fin H) (q : I → ℝ) (b u : ℝ) :=
  2*b * accept F (dark q b u) k

def kernel (F : I → Fin H) (k : Fin H) (q : I → ℝ) (b : ℝ) :=
  ∫ u in Icc (0:ℝ) 1, raw F k q b u

theorem raw_meas {X : Type*} [MeasurableSpace X] (F : I → Fin H) (k : Fin H)
    {q : X → I → ℝ} {b u : X → ℝ} (hq : ∀ i, Measurable fun x => q x i)
    (hb : Measurable b) (hu : Measurable u) :
    Measurable fun x => raw F k (q x) (b x) (u x) := by
  apply (measurable_const.mul hb).mul
  apply select (fun x => dark (q x) (b x) (u x)) _ (fun T => accept F T k)
  intro i
  simp only [dark, mem_filter, mem_univ, true_and]
  exact measurableSet_lt hu (measurable_const.sub ((hq i).div hb))

theorem kernel_meas {X : Type*} [MeasurableSpace X] (F : I → Fin H) (k : Fin H)
    {q : X → I → ℝ} {b : X → ℝ} (hq : ∀ i, Measurable fun x => q x i)
    (hb : Measurable b) :
    Measurable fun x => kernel F k (q x) (b x) := by
  have h : Measurable (Function.uncurry fun x u => raw F k (q x) (b x) u) :=
    raw_meas F k (q := fun p : X × ℝ => q p.1) (fun i => (hq i).comp measurable_fst)
      (hb.comp measurable_fst) measurable_snd
  exact h.stronglyMeasurable.integral_prod_right.measurable

omit [DecidableEq I] in
theorem raw_bounds (F : I → Fin H) (k : Fin H) (q : I → ℝ) {b u : ℝ}
    (hh : 1 ≤ H) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hs : 3*(univ.filter (fun j => q j ≠ b)).card ≤ H) :
    raw F k q b u ∈ Icc (0:ℝ) (2*b) := by
  rcases hb.eq_or_lt with h|h
  · simp [raw, ← h]
  have ha := legal hh F _ k (sparse q h hu hs)
  exact ⟨mul_nonneg (by positivity) ha.1, mul_le_of_le_one_right (by positivity) ha.2⟩

theorem raw_int (F : I → Fin H) (k : Fin H) (q : I → ℝ) {b : ℝ}
    (hh : 1 ≤ H) (hb : 0 ≤ b)
    (hs : 3*(univ.filter (fun j => q j ≠ b)).card ≤ H) :
    IntegrableOn (raw F k q b) (Icc (0:ℝ) 1) := by
  have h : Measurable (raw F k q b) :=
    raw_meas F k (q := fun _ => q) (b := fun _ => b) (fun _ => measurable_const)
      measurable_const measurable_id
  apply (integrable_const (2*b)).mono' h.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have e := raw_bounds F k q hh hb hu.1 hs
  rw [Real.norm_eq_abs, abs_of_nonneg e.1]
  exact e.2

theorem kernel_bounds (F : I → Fin H) (k : Fin H) (q : I → ℝ) {b : ℝ}
    (hh : 1 ≤ H) (hb : 0 ≤ b)
    (hs : 3*(univ.filter (fun j => q j ≠ b)).card ≤ H) :
    kernel F k q b ∈ Icc (0:ℝ) (2*b) := by
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact (raw_bounds F k q hh hb hu.1 hs).1
  · have h := setIntegral_mono_on (raw_int F k q hh hb hs) (integrable_const (2*b))
      measurableSet_Icc (fun _ hu => (raw_bounds F k q hh hb hu.1 hs).2)
    simpa [kernel, setIntegral_const, Real.volume_real_Icc] using h

theorem kernel_exact (i : I) (q : I → ℝ) {b : ℝ} (hh : 1 ≤ H)
    (hq : q i ∈ Icc (0:ℝ) b)
    (hs : 3*(univ.filter (fun j => q j ≠ b)).card ≤ H) :
    ∑ F : I → Fin H, weight F * kernel F (F i) q b = q i := by
  rcases (hq.1.trans hq.2).eq_or_lt with hb|hb
  · have hz := le_antisymm (hq.2.trans hb.ge) hq.1
    simp [kernel, raw, ← hb, hz]
  have e := exact_hash q i hb hq hh hs
  unfold kernel
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun F _ => (raw_int F (F i) q hh hb.le hs).const_mul (weight F))]
  exact e

variable {O : Type} [Fintype O]

def fill (r v : O → ℝ) (o : O) := v o + (1-∑ j, v j)*r o

def output (F : I → Fin H) (k : Fin H) (q : O → I → ℝ) (b r : O → ℝ) :=
  fill r (fun o => kernel F k (q o) (b o))

theorem output_law (F : I → Fin H) (k : Fin H) (q : O → I → ℝ) (b r : O → ℝ)
    (hh : 1 ≤ H) (hb : ∀ o, 0 ≤ b o) (hbt : ∑ o, 2*b o ≤ 1)
    (hr : ∀ o, 0 ≤ r o) (hrt : ∑ o, r o = 1)
    (hs : ∀ o, 3*(univ.filter (fun j => q o j ≠ b o)).card ≤ H) :
    (∀ o, 0 ≤ output F k q b r o) ∧ ∑ o, output F k q b r o = 1 := by
  have h := fun o => kernel_bounds F k (q o) hh (hb o) (hs o)
  have hi := (sum_le_sum (s := univ) (fun o _ => (h o).2)).trans hbt
  constructor
  · intro o
    exact add_nonneg (h o).1 (mul_nonneg (sub_nonneg.mpr hi) (hr o))
  · unfold output fill
    rw [sum_add_distrib, ← mul_sum, hrt, mul_one, add_sub_cancel]

theorem output_exact (i : I) (q : O → I → ℝ) (b r : O → ℝ)
    (hh : 1 ≤ H) (hq : ∀ o, q o i ∈ Icc (0:ℝ) (b o))
    (hs : ∀ o, 3*(univ.filter (fun j => q o j ≠ b o)).card ≤ H) (o : O) :
    ∑ F : I → Fin H, weight F * output F (F i) q b r o = fill r (fun j => q j i) o := by
  unfold output fill
  simp_rw [mul_add, ← mul_assoc (weight _) _ (r o), mul_sub, mul_one, mul_sum]
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, weight_total hh,
    kernel_exact i _ hh (hq o) (hs o), sum_comm]
  simp_rw [fun j => kernel_exact i (q j) hh (hq j) (hs j)]

theorem output_meas {X : Type*} [MeasurableSpace X] (F : I → Fin H) (k : Fin H)
    {q : X → O → I → ℝ} {b r : X → O → ℝ}
    (hq : ∀ o i, Measurable fun x => q x o i) (hb : ∀ o, Measurable fun x => b x o)
    (hr : ∀ o, Measurable fun x => r x o) (o : O) :
    Measurable fun x => output F k (q x) (b x) (r x) o := by
  have h := fun j => kernel_meas F k (q := fun x => q x j) (hq j) (hb j)
  exact (h o).add ((measurable_const.sub (univ.measurable_sum (fun j _ => h j))).mul (hr o))
end PaperOne.Compress
end
end

section
-- Step
open MeasureTheory Finset Filter Topology
open Set (Icc)
noncomputable section
namespace PaperOne.Public

variable {X Y O T : Type} [MeasurableSpace X] [MeasurableSpace Y] [Fintype O]
  {H : ℕ}

structure Step (X Y O T : Type) [MeasurableSpace X] [MeasurableSpace Y] [Fintype O]
    (H : ℕ) where
  enc : T → X → Fin H → ℝ
  dec : T → Y → Fin H → O → ℝ
  em : ∀ t k, Measurable fun x => enc t x k
  dm : ∀ t k o, Measurable fun y => dec t y k o
  ep : ∀ t x k, 0 ≤ enc t x k
  dp : ∀ t y k o, 0 ≤ dec t y k o
  et : ∀ t x, ∑ k, enc t x k = 1
  dt : ∀ t y k, ∑ o, dec t y k o = 1

def Step.response (s : Step X Y O T H) (x : X) (y : Y) (o : O) (t : T) :=
  ∑ k, s.enc t x k * s.dec t y k o

theorem Step.range (s : Step X Y O T H) (x : X) (y : Y) (o : O) (t : T) :
    s.response x y o t ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun k _ => mul_nonneg (s.ep _ _ _) (s.dp _ _ _ _)
  · refine le_trans ?_ (s.et t x).le
    apply sum_le_sum
    intro k _
    apply mul_le_of_le_one_right (s.ep _ _ _)
    exact (single_le_sum (f := s.dec t y k) (fun i _ => s.dp _ _ _ i)
      (mem_univ o)).trans (s.dt t y k).le

variable {I : Type} [Fintype I] [DecidableEq I]

structure Fine (X Y O I : Type) [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype O] [Fintype I] (H : ℕ) where
  v : X → I → ℝ
  q : Y → O → I → ℝ
  b : Y → O → ℝ
  r : Y → O → ℝ
  hh : 1 ≤ H
  vm : ∀ i, Measurable fun x => v x i
  qm : ∀ o i, Measurable fun y => q y o i
  bm : ∀ o, Measurable fun y => b y o
  rm : ∀ o, Measurable fun y => r y o
  vp : ∀ x i, 0 ≤ v x i
  vt : ∀ x, ∑ i, v x i = 1
  qp : ∀ y o i, q y o i ∈ Icc (0:ℝ) (b y o)
  bp : ∀ y o, 0 ≤ b y o
  bt : ∀ y, ∑ o, 2*b y o ≤ 1
  rp : ∀ y o, 0 ≤ r y o
  rt : ∀ y, ∑ o, r y o = 1
  sparse : ∀ y o, 3*(univ.filter (fun i => q y o i ≠ b y o)).card ≤ H

namespace Fine
open PaperOne.Compress
variable (s : Fine X Y O I H)

def step : Step X Y O (I → Fin H) H where
  enc F x k := ∑ i, if F i = k then s.v x i else 0
  dec F y k := output F k (s.q y) (s.b y) (s.r y)
  em F k := univ.measurable_sum fun i _ => by
    by_cases h : F i = k
    · simp only [h, ite_true]; exact s.vm i
    · simp only [h, ite_false]; exact measurable_const
  dm F k o := output_meas F k s.qm s.bm s.rm o
  ep F x k := sum_nonneg fun i _ => by split; exact s.vp _ _; exact le_rfl
  dp F y k := (output_law F k _ _ _ s.hh (s.bp y) (s.bt y) (s.rp y) (s.rt y) (s.sparse y)).1
  et F x := by rw [sum_comm]; simpa using s.vt x
  dt F y k := (output_law F k _ _ _ s.hh (s.bp y) (s.bt y) (s.rp y) (s.rt y) (s.sparse y)).2

theorem mean (x : X) (y : Y) (o : O) :
    ∑ F, weight F * s.step.response x y o F =
      ∑ i, s.v x i * fill (s.r y) (fun a => s.q y a i) o := by
  have e (F : I → Fin H) : s.step.response x y o F =
      ∑ i, s.v x i * output F (F i) (s.q y) (s.b y) (s.r y) o := by
    simp only [Step.response, step, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp
  simp_rw [e, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_left_comm (weight _) (s.v x i), ← mul_sum]
  rw [output_exact i _ _ _ s.hh (fun a => s.qp y a i) (s.sparse y)]
end Fine
end PaperOne.Public
end
end

section
-- System
open MeasureTheory Finset Filter Topology
open Set (Icc)
noncomputable section
namespace PaperOne.Public
open PaperOne.Compress

variable {X Y O : Type} [MeasurableSpace X] [MeasurableSpace Y] [Fintype O]
  {I : ℕ → Type} [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)]
  {L : ℕ → ℕ}

def Table (I : ℕ → Type) (L : ℕ → ℕ) : ℕ → Type
  | 0 => Unit
  | r+1 => I r → Fin (L (r+1))

instance tables (I : ℕ → Type) [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)]
    (L : ℕ → ℕ) (n : ℕ) : Fintype (Table I L n) := by
  cases n <;> rw [Table] <;> infer_instance

def probW (I : ℕ → Type) [∀ r, Fintype (I r)] (L : ℕ → ℕ) :
    ∀ r, Table I L r → ℝ
  | 0, _ => 1
  | _+1, F => weight F

def publicLaw (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1)
    (hl : ∀ r, 1 ≤ L (r+1)) : Law (Table I L) where
  a := a
  ha := ha
  w := probW I L
  hw r F := by
    cases r with
    | zero => exact zero_le_one
    | succ r => exact prod_nonneg (fun _ _ => by positivity)
  norm r := by
    cases r with
    | zero => change (∑ _ : Unit, (1:ℝ)) = 1; simp
    | succ r => exact weight_total (I := I r) (hl r)

structure System (X Y O : Type) [MeasurableSpace X] [MeasurableSpace Y] [Fintype O]
    (I : ℕ → Type) [∀ r, Fintype (I r)] (L : ℕ → ℕ) where
  a : ℝ
  ha : a ∈ Icc (0:ℝ) 1
  base : Step X Y O Unit (L 0)
  fine : ∀ r, Fine X Y O (I r) (L (r+1))

namespace System
variable (s : System X Y O I L)

def law := publicLaw (I := I) s.a s.ha (fun r => (s.fine r).hh)

def step : ∀ n, Step X Y O (Table I L n) (L n)
  | 0 => s.base
  | r+1 => (s.fine r).step

def signal (x : X) (y : Y) (o : O) (w : Seed (Table I L)) :=
  (s.step w.level).response x y o w.table

def target (x : X) (y : Y) (o : O) (r : ℕ) :=
  ∑ i, (s.fine r).v x i *
    fill ((s.fine r).r y) (fun j => (s.fine r).q y j i) o

theorem exact (x : X) (y : Y) (o : O) (f : ℕ → ℝ) (p : ℝ)
    (base : (1-s.a) * s.base.response x y o () = f 0)
    (delta : ∀ r, mass s.a (r+1) * s.target x y o r = f (r+1) - f r)
    (lim : Tendsto f atTop (𝓝 p)) :
    ∫ w, s.signal x y o w ∂s.law.law = p := by
  rw [s.law.expectation (s.signal x y o) (fun w => (s.step w.level).range x y o w.table)]
  apply HasSum.tsum_eq
  rw [← hasSum_nat_add_iff' 1, sum_range_one]
  have h0 : mass s.law.a 0 * ∑ i, s.law.w 0 i * s.signal x y o ⟨0,i⟩ = f 0 := by
    change (1-s.a) * (∑ i : Unit, 1 * s.base.response x y o i) = f 0
    simpa using base
  rw [h0]
  have h1 (r : ℕ) : mass s.law.a (r+1) *
      ∑ i, s.law.w (r+1) i * s.signal x y o ⟨r+1,i⟩ = f (r+1)-f r := by
    change mass s.a (r+1) *
      ∑ F, weight F * (s.fine r).step.response x y o F = _
    rw [(s.fine r).mean]
    exact delta r
  simp_rw [h1]
  have hn (r : ℕ) : 0 ≤ f (r+1)-f r := by
    rw [← h1]
    exact mul_nonneg (pos s.ha _) (sum_nonneg fun i _ => mul_nonneg
      (s.law.hw _ i) ((s.step (r+1)).range x y o i).1)
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  simp_rw [sum_range_sub]
  exact lim.sub_const _

def encode (k : ℕ) (w : Seed (Table I L)) (x : X) : ℝ :=
  if h : k < L w.level then (s.step w.level).enc w.table x ⟨k,h⟩ else 0

def decode (k : ℕ) (o : O) (w : Seed (Table I L)) (y : Y) : ℝ :=
  if h : k < L w.level then (s.step w.level).dec w.table y ⟨k,h⟩ o else 0

theorem enc_meas (k : ℕ) : Measurable (Function.uncurry (s.encode k)) := by
  apply measurable_from_prod_countable_right
  intro w
  by_cases h : k < L w.level
  · simp only [Function.uncurry, encode, dite_eq_left h]
    exact (s.step w.level).em w.table ⟨k,h⟩
  · simp only [Function.uncurry, encode, dite_eq_right h]
    exact measurable_const

theorem dec_meas (k : ℕ) (o : O) : Measurable (Function.uncurry (s.decode k o)) := by
  apply measurable_from_prod_countable_right
  intro w
  by_cases h : k < L w.level
  · simp only [Function.uncurry, decode, dite_eq_left h]
    exact (s.step w.level).dm w.table ⟨k,h⟩ o
  · simp only [Function.uncurry, decode, dite_eq_right h]
    exact measurable_const

theorem signal_eq (x : X) (y : Y) (o : O) (w : Seed (Table I L)) :
    (∑ k ∈ range (L w.level), s.encode k w x * s.decode k o w y) = s.signal x y o w := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  simp [encode, decode, k.isLt]

theorem realizes {d : ℕ} (hd : 4 ≤ d) {A : ℝ} (ha : 1 ≤ A)
    (cost : ∀ r, (L r:ℝ) ≤ A * ((4:ℝ)^((d:ℝ)-2))^r)
    (p : X → Y → O → ℝ) (f : X → Y → O → ℕ → ℝ)
    (base : ∀ x y o, (1-s.a) * s.base.response x y o () = f x y o 0)
    (delta : ∀ x y o r, mass s.a (r+1) * s.target x y o r = f x y o (r+1) - f x y o r)
    (lim : ∀ x y o, Tendsto (f x y o) atTop (𝓝 (p x y o))) :
    Tail s.law.law (fun w => L w.level) (1/((d:ℝ)-2)) ∧
    ∀ x y o, (∫ w, (∑ k ∈ range (L w.level), s.encode k w x * s.decode k o w y)
      ∂s.law.law) = p x y o := by
  refine ⟨s.law.cost hd L ha cost, ?_⟩
  intro x y o
  simp_rw [s.signal_eq]
  exact s.exact x y o _ _ (base x y o) (delta x y o) (lim x y o)
end System
end PaperOne.Public
end
end

section
-- Frame
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
noncomputable section
namespace PaperOne.Frame
abbrev U (d : ℕ) := ↥(Matrix.unitaryGroup (Fin d) ℂ)
variable {d : ℕ}
def col (g : U d) (i : Fin d) : Vec d := WithLp.toLp 2 (fun j => g.val j i)

theorem col_inner (g : U d) (i j : Fin d) :
    ⟪col g i, col g j⟫_ℂ = if i = j then 1 else 0 := by
  have e := congrArg (fun A => A i j) (Matrix.UnitaryGroup.star_mul_self g)
  simpa [col, PiLp.inner_apply, Matrix.mul_apply, Matrix.one_apply,
    Matrix.star_eq_conjTranspose, mul_comm] using e

theorem col_norm (g : U d) (i : Fin d) : ‖col g i‖ = 1 := by
  have e := col_inner g i i
  rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at e
  have hh : ‖col g i‖ ^ 2 = (1:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, Complex.ofReal_one]
    exact e
  nlinarith [norm_nonneg (col g i)]

theorem entry_le (g : U d) (i j : Fin d) : ‖g.val i j‖ ≤ 1 :=
  (PiLp.norm_apply_le (col g j) i).trans_eq (col_norm g j)

local instance instTop (d : ℕ) : IsTopologicalGroup (U d) where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

local instance instCompact (d : ℕ) : CompactSpace (U d) := by
  apply isCompact_iff_compactSpace.mp
  have hc : IsClosed (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) := by
    have e : (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) =
        {A | star A * A = 1} := by
      ext; exact Matrix.mem_unitaryGroup_iff'
    rw [e]
    exact isClosed_eq (continuous_id.star.mul continuous_id) continuous_const
  have hs : IsCompact {A : Fin d → Fin d → ℂ | ∀ j, ∀ i, A j i ∈ Metric.closedBall (0:ℂ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  exact hs.of_isClosed_subset hc (fun A hA j i => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact entry_le ⟨A,hA⟩ j i)

scoped instance instMeas (d : ℕ) : MeasurableSpace (U d) := borel (U d)
scoped instance instBorel (d : ℕ) : BorelSpace (U d) := ⟨rfl⟩

def whole (d : ℕ) : TopologicalSpace.PositiveCompacts (U d) :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

def haar (d : ℕ) : Measure (U d) := Measure.haarMeasure (whole d)

instance (d : ℕ) : IsProbabilityMeasure (haar d) :=
  ⟨Measure.haarMeasure_self (K₀ := whole d)⟩

theorem haar_left (g : U d) :
    MeasurePreserving (fun h => g * h) (haar d) (haar d) := by
  unfold haar
  exact measurePreserving_mul_left _ _

theorem col_continuous (i : Fin d) : Continuous fun g : U d => col g i :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => continuous_subtype_val.matrix_elem j i)


abbrev Sample (d : ℕ) := U d × U 1
def law (d : ℕ) : Measure (Sample d) := (haar d).prod (haar 1)
instance (d : ℕ) : IsProbabilityMeasure (law d) := by unfold law; infer_instance

theorem invariant (g : U d) (u : U 1) : MeasurePreserving
    (fun h : Sample d => (g*h.1, u*h.2)) (law d) (law d) :=
  (haar_left g).prod (haar_left u)

def x (hd : 4 ≤ d) (g : Sample d) : Pure d :=
  ⟨col g.1 ⟨0, by omega⟩, col_norm _ _⟩

def z (hd : 4 ≤ d) (g : Sample d) : Pure d :=
  ⟨col g.1 ⟨1, by omega⟩, col_norm _ _⟩

theorem ortho (hd : 4 ≤ d) (g : Sample d) : ⟪(x hd g).val,(z hd g).val⟫_ℂ = 0 := by
  unfold x z
  rw [col_inner, ite_eq_right (by simp)]

theorem xm (hd : 4 ≤ d) : Measurable (x hd) :=
  Measurable.subtype_mk ((col_continuous _).measurable.comp measurable_fst)

theorem zm (hd : 4 ≤ d) : Measurable (z hd) :=
  Measurable.subtype_mk ((col_continuous _).measurable.comp measurable_fst)

def phase (g : Sample d) : ℂ := g.2.val 0 0

theorem phase_norm (g : Sample d) : ‖phase g‖ = 1 := by
  have e := congrArg (fun A => A 0 0) g.2.property.2
  have h : phase g * star (phase g) = 1 := by
    simpa [phase, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_one] using e
  have hn := congrArg norm h
  rw [norm_one, norm_mul, norm_star] at hn
  nlinarith [norm_nonneg (phase g)]

theorem phase_m (d : ℕ) : Measurable (@phase d) :=
  (continuous_subtype_val.matrix_elem 0 0).measurable.comp measurable_snd

def y (hd : 4 ≤ d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (g : Sample d) : Pure d :=
  rotate (phase g) (phase_norm g) (tilt (x hd g) (z hd g) (ortho hd g) t ht)

theorem ym (hd : 4 ≤ d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Measurable (y hd t ht) :=
  Measurable.subtype_mk ((phase_m d).smul
    (((xm hd).subtype_val.const_smul (Real.sqrt t : ℂ)).add
      ((zm hd).subtype_val.const_smul (Real.sqrt (1-t) : ℂ))))

theorem overlap (hd : 4 ≤ d) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (g : Sample d) :
    born (x hd g) (y hd t ht g) = t :=
  (rotate_born _ _ _ _).trans (tilt_born _ _ _ _ _)

def t : ℕ → ℝ
  | 0 => 0
  | n+1 => (1/2:ℝ) * (1/((n:ℝ)+1))

theorem t_pos (n : ℕ) : t (n+1) ∈ Ioc (0:ℝ) (1/2) := by
  rw [t]
  exact ⟨by positivity, mul_le_of_le_one_right (by norm_num)
    ((div_le_one (by positivity)).mpr (by simp))⟩

theorem t_mem (n : ℕ) : t n ∈ Icc (0:ℝ) 1 := by
  cases n with
  | zero => simp [t]
  | succ n => exact ⟨(t_pos n).1.le,(t_pos n).2.trans (by norm_num)⟩

theorem t_lim : Tendsto (fun n => t (n+1)) atTop (𝓝 0) := by
  simpa only [t, mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/2 : ℝ)

def Expansion (hd : 4 ≤ d) : Prop :=
  ∀ A B : Pure d → ℝ, Measurable A → Measurable B →
    (∀ a, A a ∈ Icc (0:ℝ) 1) → (∀ b, B b ∈ Icc (0:ℝ) 1) →
    let f := fun n => ∫ g, A (x hd g) * B (y hd (t n) (t_mem n) g) ∂law d
    f 0 = 0 → ∃ c : ℕ → ℝ, Summable (fun k => |c k|) ∧
      (∑' k, |c k|) ≤ Real.sqrt (∫ g, A (x hd g) ∂law d) ∧
      (∀ n, f n = Radial.sumJ d 0 c (t n)) ∧ Radial.localMoments d c

theorem converse {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hd : 4 ≤ d) (P : Binary μ (@born d)) (spectral : Expansion hd) :
    (¬ Integrable (fun w => (P.L w : ℝ) ^ (1/((d:ℝ)-2))) μ) ∧
    ∀ b : ℝ, 1/((d:ℝ)-2) < b → ¬ Tail μ P.L b :=
  Radial.spectral_converse (ν := law d) hd P (x hd) (z hd) (xm hd) (zm hd)
    (ortho hd) phase phase_norm (phase_m d) t rfl t_mem t_pos t_lim spectral
local instance instSecond (d : ℕ) : SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℂ))

local instance instSecondU (d : ℕ) : SecondCountableTopology (U d) :=
  TopologicalSpace.Subtype.secondCountableTopology (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ))

theorem haar_right (g : U d) :
    MeasurePreserving (fun h => h * g) (haar d) (haar d) := by
  have hm : Measurable fun h : U d => h * g := (continuous_id.mul continuous_const).measurable
  refine ⟨hm, ?_⟩
  have h : (haar d).map (fun h => h*g) univ = 1 := by
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]
  unfold haar at *
  exact (Measure.haarMeasure_unique ((Measure.haarMeasure (whole d)).map
    (fun h => h*g)) (whole d)).trans (by change (Measure.map _ _ univ) • _ = _; rw [h, one_smul])

theorem realize (v : Pure d) (i : Fin d) : ∃ g : U d, col g i = v.val := by
  let f : Fin d → Vec d := fun _ => v.val
  have h : Orthonormal ℂ (({i} : Set (Fin d)).domRestrict f) := by
    refine ⟨fun _ => v.property, ?_⟩
    exact fun a b hne => (hne (Subsingleton.elim a b)).elim
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [Vec]) h
  let a := EuclideanSpace.basisFun (Fin d) ℂ
  refine ⟨⟨a.toBasis.toMatrix b, a.toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  ext j
  change (a.toBasis.toMatrix b) j i = _
  rw [Module.Basis.toMatrix_apply, hb i (mem_singleton _)]
  rfl

theorem transform (hd : 4 ≤ d) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (u : U 1) :
    ∃ k : U d, ∀ g : U d, x hd (g*k, u) = y hd r hr (g,u) := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  obtain ⟨k,hk⟩ := realize (y hd r hr (1,u)) i
  refine ⟨k, fun g => ?_⟩
  apply Subtype.ext
  ext a
  change (g.val*k.val) a i = _
  have hk' (b : Fin d) : k.val b i = u.val 0 0 *
      ((Real.sqrt r : ℂ) * (if b = i then 1 else 0) +
       (Real.sqrt (1-r) : ℂ) * (if b = j then 1 else 0)) := by
    change (col k i) b = _
    rw [hk]
    change u.val 0 0 * ((Real.sqrt r : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) b i +
      (Real.sqrt (1-r) : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) b j) = _
    rw [Matrix.one_apply, Matrix.one_apply]
  change (g.val*k.val) a i = u.val 0 0 *
      ((Real.sqrt r : ℂ) * g.val a i + (Real.sqrt (1-r) : ℂ) * g.val a j)
  simp [Matrix.mul_apply, hk', mul_add, Finset.sum_add_distrib]
  ring

/-- The same law on the unit sphere occurs on both sides of every tilted pair. -/
theorem marginal (hd : 4 ≤ d) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    (law d).map (y hd r hr) = (law d).map (x hd) := by
  ext s hs
  rw [Measure.map_apply (ym hd r hr) hs, Measure.map_apply (xm hd) hs]
  unfold law
  rw [Measure.prod_apply_symm ((ym hd r hr) hs), Measure.prod_apply_symm ((xm hd) hs)]
  refine lintegral_congr (fun u => ?_)
  obtain ⟨k,hk⟩ := transform hd r hr u
  let X := (fun g : U d => (g,u)) ⁻¹' (x hd ⁻¹' s)
  have hm : MeasurableSet X := (measurable_id.prodMk measurable_const) ((xm hd) hs)
  have e : (fun g : U d => (g,u)) ⁻¹' (y hd r hr ⁻¹' s) = (fun g => g*k) ⁻¹' X := by
    ext g
    change y hd r hr (g,u) ∈ s ↔ x hd (g*k,u) ∈ s
    rw [hk]
  rw [e]
  exact (haar_right k).measure_preimage hm.nullMeasurableSet
theorem haar_inv (d : ℕ) : MeasurePreserving Inv.inv (haar d) (haar d) := by
  have : (haar d).IsMulRightInvariant := ⟨fun g => (haar_right g).map_eq⟩
  have h : (haar d).inv univ = 1 := by
    rw [Measure.inv, Measure.map_apply measurable_inv MeasurableSet.univ, preimage_univ, measure_univ]
  refine ⟨measurable_inv, ?_⟩
  exact (Measure.haarMeasure_unique (haar d).inv (whole d)).trans
    (by change ((haar d).inv univ) • _ = _; rw [h, one_smul]; rfl)

theorem realize_two (v w : Pure d) (i j : Fin d) (hij : i ≠ j)
    (ho : ⟪v.val,w.val⟫_ℂ = 0) :
    ∃ g : U d, col g i = v.val ∧ col g j = w.val := by
  let f : Fin d → Vec d := fun a => if a = i then v.val else w.val
  have h : Orthonormal ℂ (({i,j} : Set (Fin d)).domRestrict f) := by
    constructor
    · intro a
      change ‖f a.val‖ = 1
      unfold f
      split
      · exact v.property
      · exact w.property
    · intro a b hne
      have hn : a.val ≠ b.val := fun e => hne (Subtype.ext e)
      have ha : a.val = i ∨ a.val = j := a.property
      have hb : b.val = i ∨ b.val = j := b.property
      change ⟪f a.val,f b.val⟫_ℂ = 0
      have ho' : ⟪w.val,v.val⟫_ℂ = 0 := by rw [← inner_conj_symm, ho, map_zero]
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        simp_all only [f, ite_eq_left, ite_false, Ne.symm hij, ne_eq, not_true_eq_false]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [Vec]) h
  let a := EuclideanSpace.basisFun (Fin d) ℂ
  let g : U d := ⟨a.toBasis.toMatrix b, a.toMatrix_orthonormalBasis_mem_unitary b⟩
  have e (l : Fin d) (hl : l ∈ ({i,j} : Set (Fin d))) : col g l = f l := by
    ext k
    change (a.toBasis.toMatrix b) k l = _
    rw [Module.Basis.toMatrix_apply, hb l hl]
    rfl
  exact ⟨g, by simpa [f] using e i (by simp), by simpa [f,hij.symm] using e j (by simp)⟩

def auxZ (hd : 4 ≤ d) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (g : Sample d) : Pure d :=
  rotate (phase g) (phase_norm g)
    (tilt (x hd g) ⟨-(z hd g).val, by rw [norm_neg, (z hd g).property]⟩
      (by rw [inner_neg_right, ortho, neg_zero]) (1-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)

theorem auxZ_ortho (hd : 4 ≤ d) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (g : Sample d) :
    ⟪(y hd r hr g).val,(auxZ hd r hr g).val⟫_ℂ = 0 := by
  have ho' : ⟪(z hd g).val,(x hd g).val⟫_ℂ = 0 := by
    rw [← inner_conj_symm, ortho, map_zero]
  unfold auxZ y rotate tilt
  simp only [sub_sub_cancel, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_neg_right, ortho, ho', inner_self_eq_norm_sq_to_K, (x hd g).property, (z hd g).property,
    Complex.conj_ofReal]
  ring
theorem block (hd : 4 ≤ d) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (u : U 1) :
    let i : Fin d := ⟨0, by omega⟩
    let j : Fin d := ⟨1, by omega⟩
    ∃ k : U d, ∀ (g : U d) (a : Fin d),
      (g.val*k.val) a i = u.val 0 0 *
        ((Real.sqrt r : ℂ) * g.val a i + (Real.sqrt (1-r) : ℂ) * g.val a j) ∧
      (g.val*k.val) a j = u.val 0 0 *
        ((Real.sqrt (1-r) : ℂ) * g.val a i - (Real.sqrt r : ℂ) * g.val a j) := by
  intro i j
  obtain ⟨k,hk,hz⟩ := realize_two (y hd r hr (1,u)) (auxZ hd r hr (1,u)) i j
    (by simp [i,j]) (auxZ_ortho hd r hr (1,u))
  refine ⟨k, fun g => ?_⟩
  have hk' (b : Fin d) : k.val b i = u.val 0 0 *
      ((Real.sqrt r : ℂ) * (if b = i then 1 else 0) +
       (Real.sqrt (1-r) : ℂ) * (if b = j then 1 else 0)) := by
    change (col k i) b = _
    rw [hk]
    change u.val 0 0 * ((Real.sqrt r : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) b i +
      (Real.sqrt (1-r) : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) b j) = _
    rw [Matrix.one_apply, Matrix.one_apply]
  have hz' (b : Fin d) : k.val b j = u.val 0 0 *
      ((Real.sqrt (1-r) : ℂ) * (if b = i then 1 else 0) -
       (Real.sqrt r : ℂ) * (if b = j then 1 else 0)) := by
    change (col k j) b = _
    rw [hz]
    change u.val 0 0 * ((Real.sqrt (1-r) : ℂ) * (1 : Matrix (Fin d) (Fin d) ℂ) b i +
      (Real.sqrt (1-(1-r)) : ℂ) * (-(1 : Matrix (Fin d) (Fin d) ℂ) b j)) = _
    rw [Matrix.one_apply, Matrix.one_apply, sub_sub_cancel, mul_neg, ← sub_eq_add_neg]
  have hi (a : Fin d) : (g.val*k.val) a i = u.val 0 0 *
      ((Real.sqrt r : ℂ) * g.val a i + (Real.sqrt (1-r) : ℂ) * g.val a j) := by
    simp [Matrix.mul_apply, hk', mul_add, Finset.sum_add_distrib]
    ring
  have hj (a : Fin d) : (g.val*k.val) a j = u.val 0 0 *
      ((Real.sqrt (1-r) : ℂ) * g.val a i - (Real.sqrt r : ℂ) * g.val a j) := by
    simp [Matrix.mul_apply, hz', mul_sub, Finset.sum_sub_distrib]
    ring
  exact fun a => ⟨hi a,hj a⟩

theorem swap (hd : 4 ≤ d) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (u : U 1) :
    ∃ k : U d, ∀ g : U d, x hd (g*k, u⁻¹) = y hd r hr (g,u) ∧
      y hd r hr (g*k,u⁻¹) = x hd (g,u) := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  obtain ⟨k,hk⟩ := block hd r hr u
  refine ⟨k, fun g => ?_⟩
  have hp : (u⁻¹).val 0 0 * u.val 0 0 = 1 := by
    have e := congrArg (fun A => A 0 0) u.property.1
    change star (u.val 0 0) * u.val 0 0 = 1
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_one] using e
  constructor
  · apply Subtype.ext
    ext a
    exact (hk g a).1
  · apply Subtype.ext
    ext a
    change (u⁻¹).val 0 0 * ((Real.sqrt r : ℂ) * (g.val*k.val) a i +
      (Real.sqrt (1-r) : ℂ) * (g.val*k.val) a j) = g.val a i
    rw [(hk g a).1, (hk g a).2]
    have hs : (Real.sqrt r : ℂ)^2 + (Real.sqrt (1-r) : ℂ)^2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr.1,
        Real.sq_sqrt (sub_nonneg.mpr hr.2), ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one]
    linear_combination (g.val a i) * (u⁻¹).val 0 0 * u.val 0 0 * hs + (g.val a i) * hp

/-- True exchangeability even for functions of unit vectors that do
not descend to rays. Invert the auxiliary phase while swapping the frame. -/
theorem exchange (hd : 4 ≤ d) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    (law d).map (fun g => (y hd r hr g, x hd g)) =
      (law d).map (fun g => (x hd g, y hd r hr g)) := by
  ext s hs
  have m1 := (ym hd r hr).prodMk (xm hd)
  have m2 := (xm hd).prodMk (ym hd r hr)
  rw [Measure.map_apply m1 hs, Measure.map_apply m2 hs]
  unfold law
  rw [Measure.prod_apply_symm (m1 hs), Measure.prod_apply_symm (m2 hs),
      ← (haar_inv 1).lintegral_comp (measurable_measure_prodMk_right (μ := haar d) (m2 hs))]
  refine lintegral_congr fun u => ?_
  obtain ⟨k,hk⟩ := swap hd r hr u
  let X := (fun g : U d => (g,u⁻¹)) ⁻¹' ((fun h => (x hd h,y hd r hr h)) ⁻¹' s)
  have hm : MeasurableSet X := (measurable_id.prodMk measurable_const) (m2 hs)
  have e : (fun g : U d => (g,u)) ⁻¹' ((fun h => (y hd r hr h, x hd h)) ⁻¹' s) =
      (fun g => g*k) ⁻¹' X := by
    ext g
    change (y hd r hr (g,u), x hd (g,u)) ∈ s ↔
      (x hd (g*k,u⁻¹),y hd r hr (g*k,u⁻¹)) ∈ s
    rw [(hk g).1, (hk g).2]
  rw [e]
  exact (haar_right k).measure_preimage hm.nullMeasurableSet

theorem symmetric (hd : 4 ≤ d) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1)
    {A B : Pure d → ℝ} (ha : Measurable A) (hb : Measurable B) :
    (∫ g, A (x hd g)*B (y hd r hr g) ∂law d) =
      ∫ g, B (x hd g)*A (y hd r hr g) ∂law d := by
  let f := fun p : Pure d × Pure d => A p.1 * B p.2
  have hf : Measurable f := (ha.comp measurable_fst).mul (hb.comp measurable_snd)
  have h := congrArg (fun μ => ∫ p, f p ∂μ) (exchange hd r hr)
  rw [integral_map ((ym hd r hr).prodMk (xm hd)).aemeasurable hf.aestronglyMeasurable,
      integral_map ((xm hd).prodMk (ym hd r hr)).aemeasurable hf.aestronglyMeasurable] at h
  simp only [f] at h
  exact h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => mul_comm _ _))

abbrev Triple (d : ℕ) := Sample d × U 1
def tripleLaw (d : ℕ) : Measure (Triple d) := (law d).prod (haar 1)
instance (d : ℕ) : IsProbabilityMeasure (tripleLaw d) := by unfold tripleLaw; infer_instance

def sphereLaw (hd : 4 ≤ d) := (law d).map (x hd)
def pairLaw (hd : 4 ≤ d) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :=
  (law d).map (fun g => (x hd g, y hd r hr g))

theorem one_mem {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/8)) : 1-s ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith [hs.2], by linarith [hs.1]⟩
theorem two_mem {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/8)) :
    1-4*s*(1-s) ∈ Icc (0:ℝ) 1 :=
  ⟨by nlinarith [sq_nonneg (1-2*s)], by nlinarith [hs.1,hs.2]⟩

def flipU (hd : 4 ≤ d) : U d := Classical.choose (block hd 1 ⟨by norm_num,le_rfl⟩ 1)

def center (hd : 4 ≤ d) (g : Triple d) := x hd g.1
def plus (hd : 4 ≤ d) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/8)) (g : Triple d) :=
  y hd (1-s) (one_mem hs) (g.1.1,g.2)
def minus (hd : 4 ≤ d) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/8)) (g : Triple d) :=
  y hd (1-s) (one_mem hs) (g.1.1*flipU hd,g.1.2)

theorem flip_eq (hd : 4 ≤ d) (g : U d) (a : Fin d) :
    (g.val*(flipU hd).val) a ⟨0,by omega⟩ = g.val a ⟨0,by omega⟩ ∧
    (g.val*(flipU hd).val) a ⟨1,by omega⟩ = -g.val a ⟨1,by omega⟩ := by
  simpa [flipU] using Classical.choose_spec (block hd 1 ⟨by norm_num,le_rfl⟩ 1) g a

theorem center_mp (hd : 4 ≤ d) :
    MeasurePreserving (center hd) (tripleLaw d) (sphereLaw hd) :=
  (show MeasurePreserving (x hd) (law d) (sphereLaw hd) from ⟨xm hd,rfl⟩).comp
    (measurePreserving_fst (ν := haar 1))

theorem plus_mp (hd : 4 ≤ d) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/8)) :
    MeasurePreserving (plus hd hs) (tripleLaw d) (sphereLaw hd) :=
  (show MeasurePreserving (y hd _ (one_mem hs)) (law d) (sphereLaw hd) from
    ⟨ym hd _ _, marginal hd _ _⟩).comp
    ((measurePreserving_fst (ν := haar 1)).prod (MeasurePreserving.id (haar 1)))

theorem minus_mp (hd : 4 ≤ d) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/8)) :
    MeasurePreserving (minus hd hs) (tripleLaw d) (sphereLaw hd) :=
  (show MeasurePreserving (y hd _ (one_mem hs)) (law d) (sphereLaw hd) from
    ⟨ym hd _ _, marginal hd _ _⟩).comp
    (((haar_right (flipU hd)).prod (MeasurePreserving.id (haar 1))).comp
      (measurePreserving_fst (ν := haar 1)))

theorem pair_mp (hd : 4 ≤ d) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    MeasurePreserving (fun g => (x hd g, y hd r hr g)) (law d) (pairLaw hd r hr) :=
  ⟨(xm hd).prodMk (ym hd _ _), rfl⟩

theorem center_plus (hd : 4 ≤ d) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/8)) :
    MeasurePreserving (fun g => (center hd g,plus hd hs g)) (tripleLaw d)
      (pairLaw hd _ (one_mem hs)) :=
  (pair_mp hd (one_mem hs)).comp
    ((measurePreserving_fst (ν := haar 1)).prod (MeasurePreserving.id (haar 1)))

theorem center_minus (hd : 4 ≤ d) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/8)) :
    MeasurePreserving (fun g => (center hd g,minus hd hs g)) (tripleLaw d)
      (pairLaw hd _ (one_mem hs)) := by
  have h (g : Triple d) : center hd g = x hd (g.1.1*flipU hd,g.1.2) := by
    apply Subtype.ext
    ext a
    exact (flip_eq hd g.1.1 a).1.symm
  simp_rw [h]
  exact (pair_mp hd (one_mem hs)).comp
    (((haar_right (flipU hd)).prod (MeasurePreserving.id (haar 1))).comp
      (measurePreserving_fst (ν := haar 1)))
theorem phase_cancel (u v : U 1) : (u⁻¹*v).val 0 0 * u.val 0 0 = v.val 0 0 := by
  have hp : (u⁻¹).val 0 0 * u.val 0 0 = 1 := by
    have e := congrArg (fun A => A 0 0) u.property.1
    change star (u.val 0 0) * u.val 0 0 = 1
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_one] using e
  change ((u⁻¹).val*v.val) 0 0 * u.val 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_one, mul_right_comm, hp, one_mul]

theorem double_angle {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/8)) (a b : ℂ) :
    (Real.sqrt (1-4*s*(1-s)) : ℂ) * ((Real.sqrt (1-s) : ℂ)*a + (Real.sqrt s : ℂ)*b) +
    (Real.sqrt (1-(1-4*s*(1-s))) : ℂ) * ((Real.sqrt s : ℂ)*a - (Real.sqrt (1-s) : ℂ)*b)
      = (Real.sqrt (1-s) : ℂ)*a - (Real.sqrt s : ℂ)*b := by
  have h : 0 ≤ 1-s := (one_mem hs).1
  have t : Real.sqrt (1-4*s*(1-s)) = 1-2*s := by
    rw [show 1-4*s*(1-s) = (1-2*s)^2 by ring, Real.sqrt_sq (by linarith [hs.2])]
  have u : Real.sqrt (4*s*(1-s)) = 2*Real.sqrt s*Real.sqrt (1-s) := by
    rw [Real.sqrt_mul (by have := hs.1; positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    rw [show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have es : (Real.sqrt s : ℂ)^2 = (s:ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hs.1.le]
  have ec : (Real.sqrt (1-s) : ℂ)^2 = 1-(s:ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h, Complex.ofReal_sub, Complex.ofReal_one]
  rw [sub_sub_cancel, t, u]
  push_cast
  linear_combination (2*(Real.sqrt (1-s) : ℂ)*a)*es - (2*(Real.sqrt s : ℂ)*b)*ec

theorem plus_minus_transform (hd : 4 ≤ d) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/8)) (u : U 1) :
    ∃ k : U d, ∀ g : Sample d, (plus hd hs (g,u),minus hd hs (g,u)) =
      (x hd (g.1*k,u⁻¹*g.2), y hd _ (two_mem hs) (g.1*k,u⁻¹*g.2)) := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  obtain ⟨k,hk⟩ := block hd (1-s) (one_mem hs) u
  refine ⟨k, fun g => Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    ext a
    exact (hk g.1 a).1.symm
  · apply Subtype.ext
    ext a
    change g.2.val 0 0 * ((Real.sqrt (1-s) : ℂ) * (g.1.val*(flipU hd).val) a i +
      (Real.sqrt (1-(1-s)) : ℂ) * (g.1.val*(flipU hd).val) a j) =
      (u⁻¹*g.2).val 0 0 * ((Real.sqrt (1-4*s*(1-s)) : ℂ) * (g.1.val*k.val) a i +
        (Real.sqrt (1-(1-4*s*(1-s))) : ℂ) * (g.1.val*k.val) a j)
    rw [(flip_eq hd g.1 a).1,(flip_eq hd g.1 a).2,(hk g.1 a).1,(hk g.1 a).2, sub_sub_cancel,
        mul_neg, ← sub_eq_add_neg]
    conv_rhs =>
      rw [mul_left_comm _ (u.val 0 0), mul_left_comm (Real.sqrt (1-(1-4*s*(1-s))) : ℂ)
        (u.val 0 0), ← mul_add, ← mul_assoc, phase_cancel, double_angle hs]

theorem plus_minus (hd : 4 ≤ d) {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (1/8)) :
    MeasurePreserving (fun g => (plus hd hs g,minus hd hs g)) (tripleLaw d)
      (pairLaw hd _ (two_mem hs)) := by
  have hm := (plus_mp hd hs).measurable.prodMk (minus_mp hd hs).measurable
  refine ⟨hm, ?_⟩
  ext E hE
  rw [Measure.map_apply hm hE]
  unfold tripleLaw
  rw [Measure.prod_apply_symm (hm hE)]
  have h : ∀ u : U 1, law d ((fun g => (g,u)) ⁻¹'
      ((fun g => (plus hd hs g,minus hd hs g)) ⁻¹' E)) = pairLaw hd _ (two_mem hs) E := by
    intro u
    obtain ⟨k,hk⟩ := plus_minus_transform hd hs u
    have mp := (pair_mp hd (two_mem hs)).comp ((haar_right k).prod (haar_left u⁻¹))
    have e : (fun g => (g,u)) ⁻¹' ((fun g => (plus hd hs g,minus hd hs g)) ⁻¹' E) =
        (fun g : Sample d => (x hd (g.1*k,u⁻¹*g.2),
          y hd _ (two_mem hs) (g.1*k,u⁻¹*g.2))) ⁻¹' E := by
      ext g
      simp only [mem_preimage, hk]
    rw [e]
    exact mp.measure_preimage hE.nullMeasurableSet
  simp_rw [h]
  simp

end PaperOne.Frame
end
end

section
-- Harmonics
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace PaperOne.Harmonics
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : ℕ → Submodule ℝ H) [∀ n, (S n).HasOrthogonalProjection]

/-- Orthogonal layer of degree n. The bottom space S 0 is zero. -/
def layer (n : ℕ) (x : H) := (S (n+1)).starProjection x - (S n).starProjection x

theorem in_layer (hs : Monotone S) (n : ℕ) (x : H) : layer S n x ∈ S (n+1) :=
  (S (n+1)).sub_mem ((S (n+1)).starProjection_apply_mem x)
    (hs (Nat.le_succ n) ((S n).starProjection_apply_mem x))

theorem ortho (hs : Monotone S) (n : ℕ) (x : H) {v : H} (hv : v ∈ S n) :
    ⟪layer S n x,v⟫ = 0 := by
  have a := Submodule.starProjection_inner_eq_zero x v hv
  have b := Submodule.starProjection_inner_eq_zero x v (hs (Nat.le_succ n) hv)
  rw [inner_sub_left] at a b
  rw [layer,inner_sub_left]
  linarith

theorem norm_sq (hs : Monotone S) (x : H) (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖layer S n x‖ ^ 2) ≤ ‖x‖^2 := by
  have step (n : ℕ) : ‖layer S n x‖^2 =
      ‖(S (n+1)).starProjection x‖^2 - ‖(S n).starProjection x‖^2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (ortho S hs n x ((S n).starProjection_apply_mem x))
    rw [show layer S n x + (S n).starProjection x =
        (S (n+1)).starProjection x from sub_add_cancel _ _] at h
    nlinarith
  simp_rw [step]
  rw [Finset.sum_range_sub (fun n => ‖(S n).starProjection x‖^2)]
  exact (sub_le_self _ (sq_nonneg _)).trans
    (pow_le_pow_left₀ (norm_nonneg _) ((S N).norm_starProjection_apply_le x) _)

def coeff (x y : H) (n : ℕ) : ℝ := ⟪layer S n x,layer S n y⟫

theorem mass (hs : Monotone S) (x y : H) :
    Summable (fun n => |coeff S x y n|) ∧
      (∑' n, |coeff S x y n|) ≤ ‖x‖ * ‖y‖ := by
  have h (N : ℕ) : (∑ n ∈ Finset.range N, |coeff S x y n|) ≤ ‖x‖ * ‖y‖ := by
    refine (Finset.sum_le_sum (fun n _ => abs_real_inner_le_norm (layer S n x)
      (layer S n y))).trans ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun n => ‖layer S n x‖) (fun n => ‖layer S n y‖)
    have le := hcs.trans (mul_le_mul (norm_sq S hs x N) (norm_sq S hs y N)
      (by positivity) (sq_nonneg _))
    rw [← mul_pow] at le
    exact le_of_sq_le_sq le (by positivity)
  exact ⟨summable_of_sum_range_le (fun _ => abs_nonneg _) h,
    Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) h⟩

/-- It suffices to know triangularity on the polynomial filtration. -/
theorem eigen (hs : Monotone S) (T : H →L[ℝ] H) (a : ℕ → ℝ)
    (sym : ∀ u v, ⟪T u,v⟫ = ⟪u,T v⟫)
    (tri : ∀ n, ∀ u ∈ S (n+1), T u - a n • u ∈ S n)
    (h0 : S 0 = ⊥) (n : ℕ) (x : H) :
    T (layer S n x) = a n • layer S n x := by
  have inv (m : ℕ) (v : H) (hv : v ∈ S m) : T v ∈ S m := by
    cases m with
    | zero => simp only [h0, Submodule.mem_bot] at hv ⊢; rw [hv,map_zero]
    | succ m =>
      have hh := (S (m+1)).add_mem (hs (Nat.le_succ m) (tri m v hv))
        ((S (m+1)).smul_mem (a m) hv)
      rwa [sub_add_cancel] at hh
  have he := tri n _ (in_layer S hs n x)
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  rw [inner_sub_left, sym, real_inner_smul_left,
    ortho S hs n x (inv n _ he), ortho S hs n x he, mul_zero, sub_zero]

theorem pairing (hs : Monotone S) (x y : H) (n : ℕ) :
    ⟪x,layer S n y⟫ = coeff S x y n := by
  have a := Submodule.starProjection_inner_eq_zero x _ (in_layer S hs n y)
  have b := ortho S hs n y ((S n).starProjection_apply_mem x)
  rw [real_inner_comm] at b
  rw [inner_sub_left] at a
  rw [coeff,show layer S n x = (S (n+1)).starProjection x - (S n).starProjection x from rfl,inner_sub_left,b,sub_zero]
  exact sub_eq_zero.mp a

/-- Approximation is only required for the image. This allows inputs with
arbitrary phase dependence, even if the probes cannot approximate them. -/
theorem proj_lim (hs : Monotone S) {v : H}
    (hd : v ∈ closure (⋃ n, (S n : Set H))) :
    Tendsto (fun n => (S n).starProjection v) atTop (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨w,hw,h⟩ := Metric.mem_closure_iff.mp hd ε hε
  obtain ⟨k,hk⟩ := mem_iUnion.mp hw
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [dist_comm,dist_eq_norm_sub, Submodule.starProjection_minimal]
  rw [dist_eq_norm_sub] at h
  exact lt_of_le_of_lt (ciInf_le (f := fun z : S n => ‖v - (z : H)‖)
    ⟨0, by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩ ⟨w,hs hn hk⟩) h

theorem expansion (hs : Monotone S) (h0 : S 0 = ⊥) (x y : H)
    (T : H →L[ℝ] H) (a : ℕ → ℝ) (sym : ∀ u v, ⟪T u,v⟫ = ⟪u,T v⟫)
    (tri : ∀ n, ∀ u ∈ S (n+1), T u - a n • u ∈ S n)
    (hd : T x ∈ closure (⋃ n, (S n : Set H)))
    (ha : Summable (fun n => coeff S x y n * a n)) :
    HasSum (fun n => coeff S x y n * a n) ⟪x,T y⟫ := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm ha.norm, ← sym]
  have h (n : ℕ) : coeff S x y n * a n =
      ⟪(S (n+1)).starProjection (T x), y⟫ - ⟪(S n).starProjection (T x), y⟫ := by
    have hp (m : ℕ) : ⟪(S m).starProjection (T x),y⟫ = ⟪T x,(S m).starProjection y⟫ := by
      have p := Submodule.starProjection_inner_eq_zero (T x) _ ((S m).starProjection_apply_mem y)
      have q := Submodule.starProjection_inner_eq_zero y _ ((S m).starProjection_apply_mem (T x))
      rw [real_inner_comm,inner_sub_right] at q
      rw [inner_sub_left] at p
      linarith
    rw [hp,hp,← inner_sub_right, show (S (n+1)).starProjection y - (S n).starProjection y =
      layer S n y from rfl, sym, eigen S hs T a sym tri h0, real_inner_smul_right, pairing S hs,
      mul_comm]
  simp_rw [h, Finset.sum_range_sub (fun n => ⟪(S n).starProjection (T x),y⟫)]
  have hz : (S 0).starProjection (T x) = 0 := by
    have m := (S 0).starProjection_apply_mem (T x)
    have hbot : (S 0).starProjection (T x) ∈ (⊥ : Submodule ℝ H) := (le_of_eq h0) m
    simpa only [Submodule.mem_bot] using hbot
  simp_rw [hz,inner_zero_left,sub_zero]
  exact (proj_lim S hs hd).inner tendsto_const_nhds



variable {U : Type*} (p : ℕ → U → H)

def probes (n : ℕ) : Set H := {v | ∃ k < n, ∃ u, p k u = v}
def levels (n : ℕ) : Submodule ℝ H := (Submodule.span ℝ (probes p n)).topologicalClosure

theorem closed (n : ℕ) : IsClosed (levels p n : Set H) := by
  rw [levels, Submodule.topologicalClosure_coe]
  exact isClosed_closure

instance projections [CompleteSpace H] (n : ℕ) : (levels p n).HasOrthogonalProjection := by
  let : CompleteSpace (levels p n) := (closed p n).completeSpace_coe
  infer_instance

theorem nested : Monotone (levels p) := by
  intro i j hij
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro v ⟨k,hk,u,rfl⟩
  exact ⟨k,hk.trans_le hij,u,rfl⟩

theorem empty : levels p 0 = ⊥ := by
  have e : probes p 0 = ∅ := by ext; simp [probes]
  rw [levels, e, Submodule.span_empty]
  exact bot_unique (Submodule.topologicalClosure_minimal _ le_rfl
    (by simp [Submodule.bot_coe]))

theorem probe_mem (k n : ℕ) (u : U) (h : k < n) : p k u ∈ levels p n := by
  apply Submodule.le_topologicalClosure
  exact Submodule.subset_span ⟨k,h,u,rfl⟩

theorem triangular (T : H →L[ℝ] H) (a : ℕ → ℝ)
    (ht : ∀ k u, T (p k u) - a k • p k u ∈ levels p k)
    (n : ℕ) (v : H) (hv : v ∈ levels p (n+1)) :
    T v - a n • v ∈ levels p n := by
  have hmem (w : H) (hw : w ∈ Submodule.span ℝ (probes p (n+1))) :
      T w - a n • w ∈ levels p n := by
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k,hk,u,rfl⟩ := hz
      by_cases h : k = n
      · subst k; exact ht n u
      have hm := probe_mem p k n u (by omega)
      have me := (levels p n).add_mem ((nested p (by omega : k ≤ n)) (ht k u))
        ((levels p n).smul_mem (a k) hm)
      rw [sub_add_cancel] at me
      exact (levels p n).sub_mem me ((levels p n).smul_mem _ hm)
    | zero => simp
    | add x y _ _ ih jh =>
      rw [map_add, smul_add, add_sub_add_comm]
      exact (levels p n).add_mem ih jh
    | smul c x _ ih =>
      rw [map_smul,smul_comm (a n),← smul_sub]
      exact (levels p n).smul_mem _ ih
  have hc : Continuous (fun w => T w - a n • w) := by fun_prop
  exact closure_minimal (fun _ h => hmem _ h) ((closed p n).preimage hc) hv

/-- The entire coefficient expansion follows from triangular action on
one family of probes and approximation of the image by their span. -/
theorem radial_expansion [CompleteSpace H] {d : ℕ} (hd : 4 ≤ d)
    (x y : H) (T : H →L[ℝ] H) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2))
    (sym : ∀ u v, ⟪T u,v⟫ = ⟪u,T v⟫)
    (action : ∀ k u, T (p k u) - Radial.J d k 0 t • p k u ∈ levels p k)
    (approx : T x ∈ closure (⋃ n, (levels p n : Set H))) :
    ⟪x,T y⟫ = Radial.sumJ d 0 (coeff (levels p) x y) t := by
  exact (expansion (levels p) (nested p) (empty p) x y T (fun n => Radial.J d n 0 t)
    sym (triangular p T _ action) approx
    (Radial.summ hd (by omega : 2*0 ≤ d-2) (mass _ (nested p) x y).1 ht)).tsum_eq.symm



open Finset
theorem vand (m k n : ℕ) (hk : k ≤ n) :
    ((m+k).choose k : ℝ) =
      ∑ i ∈ range (n+1), (m.choose i:ℝ) * (k.choose i:ℝ) := by
  rw [← Polynomial.coeff_X_add_one_pow, pow_add, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_X_add_one_pow]
  trans ∑ i ∈ range (k+1), (m.choose i:ℝ) * (k.choose i:ℝ)
  · exact sum_congr rfl (fun i hi => by rw [Nat.choose_symm (mem_range_succ_iff.mp hi)])
  · apply sum_subset (range_mono (Nat.succ_le_succ hk))
    intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega : k < i)]
    simp

theorem row (n i : ℕ) (hi : i ≤ n) (t : ℝ) :
    (∑ k ∈ range (n+1), (n.choose k:ℝ) * k.choose i * t^k * (-1:ℝ)^(n-k)) =
      (n.choose i:ℝ) * t^i * (t-1)^(n-i) := by
  have e : n+1 = i+(n-i+1) := by omega
  conv_lhs => arg 1; rw [e]
  rw [sum_range_add, sum_eq_zero (s := range i), zero_add, sub_eq_add_neg t, add_pow, mul_sum]
  · apply sum_congr rfl
    intro j _
    rw [← Nat.cast_mul, Nat.choose_mul (by omega : i ≤ i+j), Nat.add_sub_cancel_left,
       Nat.cast_mul, pow_add, show n-(i+j) = n-i-j by omega]
    ring
  · intro k hk
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hk : k < i)]
    simp

theorem term_formula (d n k : ℕ) (hd : 4 ≤ d) (hk : k ≤ n) :
    Radial.D d n k / (k.factorial:ℝ) =
      (-1:ℝ)^(n-k) * n.choose k * (n+(d-2)+k).choose k / (n+(d-2)).choose (d-2) := by
  induction k with
  | zero => simp [Radial.D]
  | succ k ih =>
    have h1 : (n.choose (k+1):ℝ)*((k:ℝ)+1) = (n.choose k:ℝ)*(n-k:ℝ) := by
      have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq n k)
      simpa [Nat.cast_sub (by omega : k ≤ n)] using h
    have h2 : ((n+(d-2)+k+1).choose (k+1):ℝ)*((k:ℝ)+1) =
        ((n+(d-2)+k).choose k:ℝ)*((n:ℝ)+d+k-1) := by
      have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.add_one_mul_choose_eq (n+(d-2)+k) k)
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : 2 ≤ d)] at h
      rw [show (n:ℝ)+d+k-1 = n+(d-2:ℝ)+k+1 by ring]
      push_cast at h
      linear_combination -h
    have h3 : eig d k - eig d n = -((n:ℝ)-k)*((n:ℝ)+d+k-1) := by unfold eig; ring
    have recu := ih (by omega)
    rw [show n-k = n-(k+1)+1 by omega, pow_succ] at recu
    rw [Radial.D, h3, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      ← Nat.add_assoc (n+(d-2))]
    apply mul_left_cancel₀ (by positivity : (((k:ℝ)+1)^2) ≠ 0)
    calc
      _ = (-((n:ℝ)-k)*((n:ℝ)+d+k-1)) * (Radial.D d n k / k.factorial) := by field_simp
      _ = (-1:ℝ)^(n-(k+1)) * ((n.choose k:ℝ)*(n-k:ℝ)) *
          (((n+(d-2)+k).choose k:ℝ)*((n:ℝ)+d+k-1)) / (n+(d-2)).choose (d-2) := by
          rw [recu]; ring
      _ = _ := by rw [← h1,← h2]; ring


/-- Coefficient from squaring the binomial expansion and cancelling
unequal phase powers, then using the complex-sphere moment. -/
def weight (d n i : ℕ) (t : ℝ) :=
  (n.choose i:ℝ)^2 * t^i * (1-t)^(n-i) / (n-i+(d-2)).choose (d-2)

theorem bin_ratio (n s i : ℕ) (hi : i ≤ n) :
    (n.choose i:ℝ)^2 / (n-i+s).choose s =
    (n.choose i:ℝ) * (n+s).choose i / (n+s).choose s := by
  have h := Nat.choose_mul (n := n+s) hi
  have h0 := Nat.choose_symm (by omega : s ≤ n+s)
  have h1 := Nat.choose_symm (by omega : s ≤ n-i+s)
  rw [Nat.add_sub_cancel] at h0 h1
  rw [show n+s-i = n-i+s by omega,h0,h1] at h
  have h1 : 0 < ((n+s).choose s : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have h2 : 0 < ((n-i+s).choose s : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_eq_div_iff h2.ne' h1.ne', sq]
  exact_mod_cast (show n.choose i * n.choose i * (n+s).choose s =
    n.choose i * (n+s).choose i * (n-i+s).choose s by
    rw [mul_assoc, mul_comm (n.choose i) ((n+s).choose s), h, ← mul_assoc])

/-- Identification of the top monomial coefficient, by a finite
Vandermonde transform. No harmonic decomposition is assumed. -/
theorem diagonal (d n : ℕ) (hd : 4 ≤ d) (t : ℝ) :
    Radial.J d n 0 t =
    ∑ i ∈ range (n+1), weight d n i t * (-1:ℝ)^(n-i) := by
  let Z : ℕ → ℕ → ℝ := fun k i => ((n+(d-2)).choose i:ℝ) *
    ((n.choose k:ℝ) * k.choose i * t^k * (-1:ℝ)^(n-k)) / (n+(d-2)).choose (d-2)
  calc
    _ = ∑ k ∈ range (n+1), ∑ i ∈ range (n+1), Z k i := by
      unfold Radial.J
      apply sum_congr rfl
      intro k hk
      have h := mem_range_succ_iff.mp hk
      rw [Radial.term,zero_add,term_formula d n k hd h,vand _ k n h,
        mul_sum, sum_div, sum_mul]
      apply sum_congr rfl
      intro i _
      unfold Z
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      unfold Z weight
      rw [← sum_div, ← mul_sum, row n i (mem_range_succ_iff.mp hi),
        show t-1 = (1-t)*(-1) by ring, mul_pow]
      have eq := bin_ratio n (d-2) i (mem_range_succ_iff.mp hi)
      linear_combination -(t^i*(1-t)^(n-i)*(-1:ℝ)^(n-i)) * eq


/-- Probe with value s^i (1-s)^j when p k u evaluates to s^k. -/
def mixed (u : U) (i : ℕ) : ℕ → H
  | 0 => p i u
  | j+1 => mixed u i j - mixed u (i+1) j

theorem mixed_top (u : U) (i j : ℕ) :
    mixed p u i j - ((-1:ℝ)^j) • p (i+j) u ∈ levels p (i+j) := by
  induction j generalizing i with
  | zero => simp [mixed]
  | succ j ih =>
    rw [mixed, pow_succ, show i+j.succ = i+1+j by omega, mul_neg_one,neg_smul,
      sub_sub, ← sub_eq_add_neg]
    apply (levels p (i+1+j)).sub_mem _ (ih (i+1))
    have h := (levels p (i+1+j)).add_mem (nested p (by omega : i+j ≤ i+1+j) (ih i))
      ((levels p (i+1+j)).smul_mem ((-1:ℝ)^j) (probe_mem p (i+j) _ u (by omega)))
    rwa [sub_add_cancel] at h

theorem triangular_moment {d : ℕ} (hd : 4 ≤ d) (T : H →L[ℝ] H) (t : ℝ)
    (moment : ∀ n u, T (p n u) =
      ∑ i ∈ range (n+1), weight d n i t • mixed p u i (n-i))
    (n : ℕ) (u : U) : T (p n u) - Radial.J d n 0 t • p n u ∈ levels p n := by
  rw [moment,diagonal d n hd,Finset.sum_smul,← sum_sub_distrib]
  apply Submodule.sum_mem
  intro i hi
  have he := mixed_top p u i (n-i)
  rw [Nat.add_sub_of_le (mem_range_succ_iff.mp hi)] at he
  rw [mul_smul, ← smul_sub]
  exact (levels p n).smul_mem _ he

theorem expansion_of_moments [CompleteSpace H] {d : ℕ} (hd : 4 ≤ d)
    (x y : H) (T : H →L[ℝ] H) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/2))
    (sym : ∀ u v, ⟪T u,v⟫ = ⟪u,T v⟫)
    (moment : ∀ n u, T (p n u) =
      ∑ i ∈ range (n+1), weight d n i t • mixed p u i (n-i))
    (approx : T x ∈ closure (⋃ n, (levels p n : Set H))) :
    ⟪x,T y⟫ = Radial.sumJ d 0 (coeff (levels p) x y) t :=
  radial_expansion p hd x y T ht sym (triangular_moment p hd T t moment) approx


/-- Conditional on a first ray with overlap s, set c equal to the
fixed projected amplitude and Z to the random perpendicular amplitude.
Only the mixed moments of Z enter this reduction. -/
theorem conditional_moment {G : Type*} [MeasurableSpace G] (μ : Measure G) (d n : ℕ)
    (c : ℂ) (Z : G → ℂ) (s t : ℝ)
    (hc : c * star c = ((t*s:ℝ) : ℂ))
    (hint : ∀ i j : ℕ, Integrable (fun g => Z g ^ i * star (Z g) ^ j) μ)
    (hz : ∀ i j : ℕ, (∫ g, Z g ^ i * star (Z g) ^ j ∂μ) =
      if i = j then (((1-t)*(1-s))^i / ((i+(d-2)).choose (d-2):ℝ) : ℝ) else 0) :
    (∫ g, ((c + Z g) * star (c + Z g)) ^ n ∂μ) =
      ((∑ i ∈ range (n+1), weight d n i t * s^i * (1-s)^(n-i) : ℝ) : ℂ) := by
  let K := fun (i j : ℕ) => c^i * star c^j * (n.choose i:ℂ) * (n.choose j:ℂ)
  let P := fun (i j : ℕ) (g : G) => Z g^(n-i) * star (Z g)^(n-j)
  have e : (fun g => ((c + Z g) * star (c + Z g)) ^ n) =
      fun g => ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), K i j * P i j g := by
    funext g
    rw [mul_pow,star_add,add_pow,add_pow,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold K P
    ring
  have hh (i j : ℕ) : Integrable (fun g => K i j * P i j g) μ :=
    (hint (n-i) (n-j)).const_mul (K i j)
  rw [e,integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hh i j)),Complex.ofReal_sum]
  apply sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _ => hh i j),sum_eq_single_of_mem i hi]
  · rw [integral_const_mul]
    unfold P K weight
    rw [hz,ite_eq_left rfl, ← mul_pow,hc]
    push_cast
    simp only [mul_pow]
    ring
  · intro j hj hne
    have h : n-i ≠ n-j := by
      simp only [Finset.mem_range] at hi hj
      omega
    rw [integral_const_mul]
    unfold P
    rw [hz,ite_eq_right h]
    simp



theorem separating_phase {i j : ℕ} (h : i ≠ j) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ q^i * star q ^j = -1 := by
  let a := Real.pi / ((i:ℝ)-j)
  refine ⟨Complex.exp ((a:ℂ)*Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
  have hne : (i:ℂ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  congr 1
  unfold a
  push_cast
  field_simp
  ring

theorem offdiag {G : Type*} [MeasurableSpace G] (μ : Measure G)
    (Z : G → ℂ) (hm : Measurable Z)
    (inv : ∀ q : ℂ, ‖q‖ = 1 → μ.map (fun g => q * Z g) = μ.map Z)
    {i j : ℕ} (hne : i ≠ j) :
    (∫ g, Z g ^ i * star (Z g) ^ j ∂μ) = 0 := by
  obtain ⟨q,hq,e⟩ := separating_phase hne
  have hfm : Measurable (fun z : ℂ => z^i * star z ^ j) := by fun_prop
  have ht := integral_map (μ := μ) (hm.const_mul q).aemeasurable hfm.aestronglyMeasurable
  rw [inv q hq, integral_map hm.aemeasurable hfm.aestronglyMeasurable] at ht
  have he (g : G) : (q * Z g)^i * star (q * Z g)^j =
      - (Z g ^ i * star (Z g) ^ j) := by
    rw [star_mul,mul_pow,mul_pow,mul_comm (star (Z g)^j),mul_mul_mul_comm,e,neg_one_mul]
  simp_rw [he,integral_neg] at ht
  linear_combination (1/2 : ℂ) * ht

theorem circle_moment {G : Type*} [MeasurableSpace G] (μ : Measure G) (d n : ℕ)
    (c : ℂ) (Z : G → ℂ) (s t : ℝ)
    (hc : ‖c‖^2 = t*s)
    (hm : Measurable Z)
    (inv : ∀ q : ℂ, ‖q‖ = 1 → μ.map (fun g => q * Z g) = μ.map Z)
    (hint : ∀ i j : ℕ, Integrable (fun g => Z g ^ i * star (Z g) ^ j) μ)
    (hz : ∀ i : ℕ, (∫ g, (‖Z g‖ ^ 2)^i ∂μ) =
      ((1-t)*(1-s))^i / ((i+(d-2)).choose (d-2):ℝ)) :
    (∫ g, (‖c + Z g‖^2)^n ∂μ) =
      ∑ i ∈ range (n+1), weight d n i t * s^i * (1-s)^(n-i) := by
  have e (z : ℂ) : z * star z = ((‖z‖^2:ℝ):ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_pow, ← Complex.ofReal_pow (‖c + Z _‖) 2, ← e]
  apply conditional_moment _ _ _ _ _ _ _ (by rw [e,hc]) hint
  intro i j
  split
  next h =>
    subst j
    rw [← hz, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with g
    rw [← mul_pow,e]; push_cast; rfl
  next h => simpa using offdiag μ Z hm inv h

open scoped PaperOne.Frame

/-- Interface for the L² realization of the frame law. Representatives
are required only almost everywhere on each marginal. -/
theorem frame_expansion [CompleteSpace H] {d : ℕ} (hd : 4 ≤ d)
    (T : ℕ → H →L[ℝ] H)
    (rep : H → Pure d → ℝ) (hm : ∀ v, Measurable (rep v))
    (norm_eq : ∀ v, ‖v‖^2 = ∫ g, (rep v (Frame.x hd g))^2 ∂Frame.law d)
    (lift : ∀ A : Pure d → ℝ, Measurable A → (∀ a, A a ∈ Set.Icc (0:ℝ) 1) →
      ∃ v, rep v =ᵐ[(Frame.law d).map (Frame.x hd)] A)
    (pair : ∀ n v w, ⟪v,T n w⟫ =
      ∫ g, rep v (Frame.x hd g) * rep w (Frame.y hd (Frame.t n) (Frame.t_mem n) g) ∂Frame.law d)
    (moment : ∀ n k u, T n (p k u) =
      ∑ i ∈ range (k+1), weight d k i (Frame.t n) • mixed p u i (k-i))
    (approx : ∀ n v, T n v ∈ closure (⋃ k, (levels p k : Set H)))
    (locality : ∀ v w, (∀ᵐ z ∂(Frame.law d).map (Frame.x hd), rep v z ∈ Set.Icc (0:ℝ) 1) →
      (∀ᵐ z ∂(Frame.law d).map (Frame.x hd), rep w z ∈ Set.Icc (0:ℝ) 1) →
      ⟪v,T 0 w⟫ = 0 → Radial.localMoments d (coeff (levels p) v w)) :
    Frame.Expansion hd := by
  have hnorm (A : Pure d → ℝ) (ha : Measurable A) (ra : ∀ a, A a ∈ Set.Icc (0:ℝ) 1)
      (v : H) (hv : rep v =ᵐ[(Frame.law d).map (Frame.x hd)] A) :
      ‖v‖ ≤ Real.sqrt (∫ g, A (Frame.x hd g) ∂Frame.law d) ∧ ‖v‖ ≤ 1 := by
    have he : ‖v‖^2 = ∫ g, (A (Frame.x hd g))^2 ∂Frame.law d := by
      rw [norm_eq]
      apply integral_congr_ae
      filter_upwards [ae_of_ae_map (Frame.xm hd).aemeasurable hv] with g hg
      exact congrArg (fun z : ℝ => z^2) hg
    have hint := bounded_integrable (μ := Frame.law d) (ha.comp (Frame.xm hd))
      (fun g => ra (Frame.x hd g))
    have hint2 := bounded_integrable (μ := Frame.law d) ((ha.comp (Frame.xm hd)).pow_const 2)
      (fun g => ⟨sq_nonneg _, pow_le_one₀ (ra _).1 (ra _).2⟩)
    have le : ‖v‖^2 ≤ ∫ g, A (Frame.x hd g) ∂Frame.law d := by
      rw [he]
      exact integral_mono hint2 hint (fun g => by
        change A (Frame.x hd g)^2 ≤ A (Frame.x hd g)
        exact pow_le_of_le_one (ra _).1 (ra _).2 (by norm_num))
    have h1 := le.trans (integral_mono hint (integrable_const (1:ℝ))
      (fun g => (ra (Frame.x hd g)).2))
    simp at h1
    exact ⟨Real.le_sqrt_of_sq_le le, by nlinarith⟩
  intro A B ha hb ra rb f hz
  obtain ⟨v,hv⟩ := lift A ha ra
  obtain ⟨w,hw⟩ := lift B hb rb
  have e (n : ℕ) : f n = ⟪v,T n w⟫ := by
    rw [pair]
    have hwm := hw
    rw [← Frame.marginal hd (Frame.t n) (Frame.t_mem n)] at hwm
    apply integral_congr_ae
    filter_upwards [ae_of_ae_map (Frame.xm hd).aemeasurable hv,
      ae_of_ae_map (Frame.ym hd _ (Frame.t_mem n)).aemeasurable hwm] with g he1 he2
    exact congrArg₂ (fun a b : ℝ => a*b) he1.symm he2.symm
  have hmass := mass _ (nested p) v w
  refine ⟨_,hmass.1,hmass.2.trans ?_,?_,locality v w ?_ ?_ ((e 0).symm.trans hz)⟩
  · exact (mul_le_of_le_one_right (norm_nonneg _) (hnorm B hb rb w hw).2).trans
      (hnorm A ha ra v hv).1
  · intro n
    have ht : Frame.t n ∈ Set.Icc (0:ℝ) (1/2) := by
      cases n with
      | zero => simp [Frame.t]
      | succ k => exact ⟨(Frame.t_pos k).1.le,(Frame.t_pos k).2⟩
    apply (e n).trans
    apply expansion_of_moments p hd v w (T n) ht _ (moment n) (approx n v)
    intro a b
    rw [real_inner_comm,pair,pair,Frame.symmetric hd _ _ (hm b) (hm a)]
  · filter_upwards [hv] with z h
    rw [h]
    exact ra z
  · filter_upwards [hw] with z h
    rw [h]
    exact rb z

/-- Uniform absolute domination uses contractivity, and therefore holds
even at exceptional overlaps 0 and 1. A missing layer contributes zero. -/
theorem absolute (hs : Monotone S) (h0 : S 0 = ⊥) (x y : H)
    (T : H →L[ℝ] H) (a : ℕ → ℝ) (sym : ∀ u v, ⟪T u,v⟫ = ⟪u,T v⟫)
    (tri : ∀ n, ∀ u ∈ S (n+1), T u - a n • u ∈ S n)
    (con : ∀ v, ‖T v‖ ≤ ‖v‖) :
    Summable fun n => coeff S x y n * a n := by
  apply Summable.of_norm_bounded (mass S hs x y).1
  intro n
  by_cases h : layer S n y = 0
  · simp [coeff,h]
  have he := con (layer S n y)
  rw [eigen S hs T a sym tri h0, norm_smul, Real.norm_eq_abs] at he
  have le := (mul_le_mul_iff_left₀ (norm_pos_iff.mpr h)).mp
    (he.trans_eq (one_mul _).symm)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) le

theorem all_overlaps [CompleteSpace H] {d : ℕ} (hd : 4 ≤ d)
    (x y : H) (T : H →L[ℝ] H) (t : ℝ)
    (sym : ∀ u v, ⟪T u,v⟫ = ⟪u,T v⟫)
    (con : ∀ v, ‖T v‖ ≤ ‖v‖)
    (moment : ∀ n u, T (p n u) =
      ∑ i ∈ range (n+1), weight d n i t • mixed p u i (n-i))
    (approx : T x ∈ closure (⋃ n, (levels p n : Set H))) :
    HasSum (fun n => coeff (levels p) x y n * Radial.J d n 0 t) ⟪x,T y⟫ := by
  have h := triangular p T (fun n => Radial.J d n 0 t) (triangular_moment p hd T t moment)
  exact expansion _ (nested p) (empty p) x y T _ sym h approx
    (absolute _ (nested p) (empty p) x y T _ sym h con)

/-- Recover the complex-sphere moments by differentiating two-coordinate
isotropy once. Here R n is the nth moment of the first squared coordinate,
and m i is the mixed (n+1-i,i) moment of two squared coordinates. The
mass relation sums the d-2 interchangeable remaining coordinates. -/
theorem sphere_moment {d : ℕ} (hd : 4 ≤ d) (R : ℕ → ℝ) (h0 : R 0 = 1)
    (iso : ∀ n : ℕ, ∃ m : ℕ → ℝ, R n - R (n+1) = ((d:ℝ)-2)*m 1 ∧
      ∀ z : ℝ, 0 ≤ z → (1+z)^(n+1) * R (n+1) =
        ∑ i ∈ range (n+2), z^i * (((n+1).choose i:ℝ)^2 * m i))
    (n : ℕ) : R n = 1 / ((n+(d-2)).choose (d-2):ℝ) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    obtain ⟨m,h,e⟩ := iso n
    have h1 := ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow (n+1)).mul_const (R (n+1)))
    have h2 := HasDerivAt.fun_sum (u := range (n+2)) (fun i _ =>
      (hasDerivAt_pow i (0:ℝ)).mul_const (((n+1).choose i:ℝ)^2 * m i))
    have ne := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 0) h1.hasDerivWithinAt
      (h2.hasDerivWithinAt.congr e (e 0 le_rfl))
    rw [sum_eq_single_of_mem 1 (by simp)] at ne
    · simp at ne
      have hrec : (1+(n:ℝ))*R n = ((n:ℝ)+d-1)*R (n+1) := by
        apply mul_left_cancel₀ (by positivity : (1+(n:ℝ)) ≠ 0)
        linear_combination (1+(n:ℝ))^2 * h - ((d:ℝ)-2)*ne
      rw [ih] at hrec
      have eq := Nat.choose_mul_succ_eq (n+(d-2)) (d-2)
      rw [show n+(d-2)+1-(d-2) = n+1 by omega, show n+(d-2)+1 = n+1+(d-2) by omega] at eq
      have hp : (0:ℝ) < (n:ℝ)+d-1 := by
        have : (4:ℝ) ≤ d := by exact_mod_cast hd
        linarith
      apply mul_left_cancel₀ hp.ne'
      rw [← hrec]
      have b : (0:ℝ) < ((n+1+(d-2)).choose (d-2):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      have a : (0:ℝ) < ((n+(d-2)).choose (d-2):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      field_simp
      have hh := congrArg (fun z : ℕ => (z:ℝ)) eq
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega : 2 ≤ d)] at hh
      push_cast at hh
      linear_combination -hh
    · intro i _ hi
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp [zero_pow (by omega : i-1 ≠ 0)]
end PaperOne.Harmonics
end
end

section
-- Locality
open Set Filter Topology MeasureTheory
noncomputable section
namespace PaperOne.Radial

variable {d n j : ℕ}

theorem endpoint_one (d n j : ℕ) :
    ((d:ℝ)+j-1)*J d n (j+1) 1 = (eig d n - eig d j)*J d n j 1 := by
  have e := ode d n j 1
  linear_combination -e

theorem eig_inc (hd : 4 ≤ d) (hj : j < n) : eig d j < eig d n := by
  have hh : (j:ℝ) < n := by exact_mod_cast hj
  have h4 : (4:ℝ) ≤ d := by exact_mod_cast hd
  unfold eig
  nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < (n:ℝ)+j+d-1 by linarith)]

theorem const_top (d n j : ℕ) (hj : n ≤ j) (x : ℝ) : J d n j x = D d n j := by
  unfold J
  rw [Finset.sum_range_succ']
  have h : ∀ k, term d n j (k+1) x = 0 := fun k => by
    unfold term
    rw [stop d n (by omega : n < j+(k+1)), zero_div, zero_mul]
  simp [h, show term d n j 0 x = D d n j by simp [term]]

def bin (d j : ℕ) : ℝ := (j+(d-2)).choose (d-2)

theorem bin_rec (hd : 4 ≤ d) (j : ℕ) :
    bin d j * ((d:ℝ)+j-1) = bin d (j+1) * ((j:ℝ)+1) := by
  have h := Nat.choose_mul_succ_eq (j+(d-2)) (d-2)
  rw [show j+(d-2)+1-(d-2) = j+1 by omega, show j+(d-2)+1 = j+1+(d-2) by omega] at h
  unfold bin
  have h' := congrArg Nat.cast (α := ℕ) (β := ℝ) h
  simp only [Nat.cast_mul] at h'
  rw [show (d:ℝ)+j-1 = ((j+1+(d-2):ℕ):ℝ) by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 2 ≤ d)]; push_cast; ring,
    ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  exact h'

theorem flip (hd : 4 ≤ d) (hj : j ≤ n) :
    bin d j * J d n j 1 = (-1:ℝ)^(n-j) * bin d n * D d n j := by
  induction hj using Nat.decreasingInduction with
  | self => rw [const_top d n n le_rfl, Nat.sub_self, pow_zero, one_mul]
  | of_succ j hj ih =>
    rw [show n-j = n-(j+1)+1 by omega, pow_succ]
    apply mul_left_cancel₀ (sub_pos.mpr (eig_inc hd hj)).ne'
    calc
      _ = (bin d j * ((d:ℝ)+j-1)) * J d n (j+1) 1 := by
        rw [mul_assoc, endpoint_one]; ring
      _ = ((j:ℝ)+1) * (bin d (j+1) * J d n (j+1) 1) := by rw [bin_rec hd]; ring
      _ = ((-1:ℝ)^(n-(j+1)) * bin d n) * (((j:ℝ)+1) * D d n (j+1)) := by rw [ih]; ring
      _ = _ := by rw [recD]; ring

theorem at_one (hd : 4 ≤ d) (n : ℕ) : J d n 0 1 = 1 := by
  have h := flip hd (Nat.zero_le n)
  have hp : 0 < bin d n := by
    unfold bin
    exact_mod_cast Nat.choose_pos (by omega : d-2 ≤ n+(d-2))
  rw [show bin d 0 = 1 by simp [bin], one_mul, Nat.sub_zero, D] at h
  rw [h]
  change (-1:ℝ)^n * bin d n * ((-1:ℝ)^n / bin d n) = 1
  field_simp
  rw [← sq_abs, abs_pow, abs_neg, abs_one, one_pow, one_pow]

/-- Near the coincidence endpoint the energy is increasing. This avoids
any dependence on frequency in the derivative estimates. -/
theorem near_bound (hd : 4 ≤ d) (n j : ℕ) {x : ℝ} (hx : x ∈ Icc (1/2:ℝ) 1) :
    |J d n j x| ≤ |J d n j 1| := by
  by_cases h : j < n
  · let u := J d n j
    let v := J d n (j+1)
    let L := eig d n - eig d j
    have hL : 0 < L := sub_pos.mpr (eig_inc hd h)
    let F := fun t => L * u t ^ 2 + t*(1-t)*v t ^ 2
    have der (t : ℝ) : HasDerivAt F
        ((1-2*t-2*(1+j-((d:ℝ)+2*j)*t))*v t^2) t := by
      have idt := hasDerivAt_id' t
      have h' := (((diff d n j t).pow 2).const_mul L).add
        ((idt.mul (idt.const_sub 1)).mul ((diff d n (j+1) t).pow 2))
      convert h' using 1
      simp only [v, L, Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, pow_one]
      push_cast
      linear_combination -2 * J d n (j+1) t * ode d n j t
    have mono : MonotoneOn F (Icc (1/2) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (continuous_iff_continuousAt.mpr (fun t => (der t).continuousAt)).continuousOn
      · exact fun t _ => (der t).differentiableAt.differentiableWithinAt
      rw [interior_Icc]
      intro t ht
      rw [(der t).deriv]
      have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
      apply mul_nonneg _ (sq_nonneg _)
      nlinarith [mul_nonneg (show 0 ≤ (d:ℝ)+2*j-1 by linarith)
        (sub_nonneg.mpr ht.1.le)]
    have he := mono hx (right_mem_Icc.mpr (hx.1.trans hx.2)) hx.2
    simp only [F, sub_self, mul_zero, zero_mul, add_zero] at he
    have hp : 0 ≤ x*(1-x)*v x^2 :=
      mul_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])) (sq_nonneg _)
    have hsq := (mul_le_mul_iff_right₀ hL).mp ((le_add_of_nonneg_right hp).trans he)
    exact sq_le_sq.mp hsq
  rw [const_top d n j (by omega), const_top d n j (by omega)]

theorem eig_pos (hd : 4 ≤ d) (n : ℕ) : 0 ≤ eig d n := by
  have h4 : (4:ℝ) ≤ d := by exact_mod_cast hd
  unfold eig
  exact mul_nonneg (by positivity) (by linarith)

theorem near_deriv (hd : 4 ≤ d) (n j : ℕ) {x : ℝ} (hx : x ∈ Icc (1/2:ℝ) 1) :
    |J d n j x| ≤ (eig d n)^j := by
  have h4 : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hpos := eig_pos hd n
  induction j generalizing x with
  | zero => simpa [at_one hd] using near_bound hd n 0 hx
  | succ j ih =>
    apply (near_bound hd n (j+1) hx).trans
    by_cases hj : j < n
    · have he : 1 ≤ (d:ℝ)+j-1 := by linarith
      have he' := congrArg abs (endpoint_one d n j)
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < (d:ℝ)+j-1),
        abs_of_pos (sub_pos.mpr (eig_inc hd hj))] at he'
      refine (le_mul_of_one_le_left (abs_nonneg _) he).trans ?_
      rw [he', pow_succ, mul_comm (_ ^ j)]
      exact mul_le_mul (sub_le_self _ (eig_pos hd j)) (ih ⟨by norm_num, le_rfl⟩)
        (abs_nonneg _) hpos
    · rw [const_top d n (j+1) (by omega), stop d n (by omega : n < j+1), abs_zero]
      positivity

theorem near_lip (hd : 4 ≤ d) (n j : ℕ) {x y : ℝ} (hx : x ∈ Icc (1/2:ℝ) 1)
    (hy : y ∈ Icc (1/2:ℝ) 1) :
    |J d n j y - J d n j x| ≤ (eig d n)^(j+1) * |y-x| := by
  simp only [← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (diff d n j t).differentiableAt) _ (convex_Icc _ _) hx hy
  intro t ht
  rw [(diff d n j t).deriv, Real.norm_eq_abs]
  exact near_deriv hd n (j+1) ht

theorem near_taylor (hd : 4 ≤ d) (n : ℕ) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (1/2)) :
    |J d n 0 (1-t) - 1 + t * J d n 1 1| ≤ (eig d n)^2*t^2 := by
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (J d n 0) (J d n 1)
    (show 1-t < 1 by linarith [ht.1])
    (continuous_iff_continuousAt.mpr (fun x => (diff d n 0 x).continuousAt)).continuousOn
    (fun x _ => diff d n 0 x)
  rw [at_one hd, show 1-(1-t)=t by ring] at he
  have h := near_lip hd n 1 (show y ∈ Icc (1/2:ℝ) 1 from ⟨by linarith [ht.2,hy.1],hy.2.le⟩)
    ⟨by norm_num, le_rfl⟩
  rw [abs_of_pos (sub_pos.mpr hy.2)] at h
  rw [show J d n 0 (1-t) - 1 + t*J d n 1 1 = (J d n 1 1 - J d n 1 y)*t by
    linear_combination (eq_div_iff ht.1.ne').mp he, abs_mul, abs_of_pos ht.1, sq t, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left
    (by linarith [hy.1]) (sq_nonneg _))) ht.1.le

/-- The squared norm of the symmetric angular difference is diagonal
with this symbol, when t is the squared sine of the rotation angle. -/
def symbol (d n : ℕ) (t : ℝ) := 6 - 8*J d n 0 (1-t) + 2*J d n 0 (1-4*t*(1-t))

theorem angular_bound (hd : 4 ≤ d) (n : ℕ) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (1/8)) :
    symbol d n t ≤ 48 * (1+eig d n)^2 * t^2 := by
  have ht' : 4*t*(1-t) ∈ Ioc (0:ℝ) (1/2) := by
    constructor
    · exact mul_pos (by linarith [ht.1]) (by linarith [ht.2])
    · nlinarith [ht.2, sq_nonneg t]
  have h0 := (abs_le.mp (near_taylor hd n ⟨ht.1,by linarith [ht.2]⟩)).1
  have h1 := (abs_le.mp (near_taylor hd n ht')).2
  have h2 := (le_abs_self _).trans (near_deriv hd n 1 (show (1:ℝ) ∈ Icc (1/2:ℝ) 1 by norm_num))
  rw [pow_one] at h2
  have hh : (4*t*(1-t))^2 ≤ 16*t^2 := by
    rw [show 16*t^2=(4*t)^2 by ring]
    apply pow_le_pow_left₀ ht'.1.le _ 2
    nlinarith [sq_nonneg t]
  unfold symbol
  have hp := eig_pos hd n
  linarith only [h0,h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg t),
    mul_le_mul_of_nonneg_left hh (sq_nonneg (eig d n)), mul_nonneg hp (sq_nonneg t),
    mul_nonneg (sq_nonneg (eig d n)) (sq_nonneg t),sq_nonneg t]

theorem near_slope (hd : 4 ≤ d) (n : ℕ) (t : ℕ → ℝ)
    (ht : ∀ i, t i ∈ Ioc (0:ℝ) (1/8)) (hlim : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun i => (1-J d n 0 (1-t i))/t i) atTop (𝓝 (eig d n / ((d:ℝ)-1))) := by
  have he : J d n 1 1 = eig d n / ((d:ℝ)-1) := by
    have h := endpoint_one d n 0
    rw [at_one hd, mul_one, show eig d 0 = 0 by simp [eig], sub_zero, Nat.cast_zero,
      add_zero, mul_comm] at h
    have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
    exact (eq_div_iff (by linarith : (d:ℝ)-1 ≠ 0)).mpr h
  have hl : Tendsto (fun i => -t i) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hlim.neg,
      Eventually.of_forall fun i => neg_ne_zero.mpr (ht i).1.ne'⟩
  rw [← he]
  apply ((diff d n 0 1).tendsto_slope_zero.comp hl).congr'
  apply Eventually.of_forall
  intro i
  simp only [Function.comp_apply, smul_eq_mul, at_one hd, inv_neg, sub_eq_add_neg, div_eq_inv_mul]
  ring

theorem weak_limit (hd : 4 ≤ d) (t : ℕ → ℝ)
    (ht : ∀ i, t i ∈ Ioc (0:ℝ) (1/8)) (hlim : Tendsto t atTop (𝓝 0))
    (a : ℕ → ℝ) (ha : Summable fun n => |a n| * eig d n) (l : ℝ)
    (hl : HasSum (fun n => a n * eig d n) l)
    (b : ℕ → ℝ)
    (hb : ∀ i, HasSum (fun n => a n * (1-J d n 0 (1-t i))) (b i)) :
    Tendsto (fun i => b i / t i) atTop (𝓝 (l / ((d:ℝ)-1))) := by
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun i n => a n * ((1-J d n 0 (1-t i))/t i))
    (g := fun n => a n * (eig d n / ((d:ℝ)-1)))
    ha (fun n => (near_slope hd n t ht hlim).const_mul (a n)) (by
      apply Eventually.of_forall
      intro i n
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (ht i).1]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [div_le_iff₀ (ht i).1]
      have hi : 1-t i ∈ Icc (1/2:ℝ) 1 := ⟨by linarith [(ht i).2], by linarith [(ht i).1]⟩
      have h := near_lip hd n 0 hi ⟨by norm_num, le_rfl⟩
      rwa [at_one hd, pow_one, sub_sub_cancel, abs_of_pos (ht i).1] at h)
  simp_rw [← mul_div_assoc, tsum_div_const, hl.tsum_eq, fun i => (hb i).tsum_eq] at h
  exact h

theorem strong_continuity (hd : 4 ≤ d) (t : ℕ → ℝ)
    (ht : ∀ i, t i ∈ Ioc (0:ℝ) (1/8)) (hlim : Tendsto t atTop (𝓝 0))
    (a : ℕ → ℝ) (ha : Summable fun n => |a n|)
    (b : ℕ → ℝ)
    (hb : ∀ i, HasSum (fun n => a n * (1-J d n 0 (1-t i))) (b i)) :
    Tendsto b atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun i n => a n * (1-J d n 0 (1-t i)))
    (g := fun _ => (0:ℝ))
    (ha.mul_right 2)
    (fun n => by
      have ht1 : Tendsto (fun i => 1 - t i) atTop (𝓝 1) := by simpa using hlim.const_sub 1
      have ht2 := (diff d n 0 1).continuousAt.tendsto.comp ht1
      simpa [Function.comp_def, at_one hd] using ((ht2.const_sub 1).const_mul (a n))) (by
      apply Eventually.of_forall
      intro i n
      rw [Real.norm_eq_abs, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hi : 1-t i ∈ Icc (1/2:ℝ) 1 := ⟨by linarith [(ht i).2], by linarith [(ht i).1]⟩
      have h := near_deriv hd n 0 hi
      exact (abs_sub _ _).trans (by rw [abs_one, show (2:ℝ) = 1+1 by norm_num]; simpa using h))
  simp_rw [tsum_zero, fun i => (hb i).tsum_eq] at h
  exact h

theorem variance (hd : 4 ≤ d) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (1/8))
    {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    {V m : ℝ} (hv : HasSum (fun n => w n * (1+eig d n)^2) V)
    (hm : HasSum (fun n => w n * symbol d n t) m) :
    m ≤ 48 * V * t^2 := by
  refine hasSum_le ?_ hm ((hv.mul_left 48).mul_right (t^2))
  intro n
  exact (mul_le_mul_of_nonneg_left (angular_bound hd n ht) (hw n)).trans (le_of_eq (by ring))

/-- No regularity of the zero set is needed. If the second difference
is nonzero at a point where the test is nonzero, the test must vanish
at one of the two shifted points. -/
theorem locality_point {a b c x y z : ℝ} (ha : a*x=0) (hb : b*y=0) (hc : c*z=0)
    (L : ℝ) :
    2*L*|a*(2*x-y-z)| ≤ L^2*((a-b)^2+(a-c)^2)+(2*x-y-z)^2 := by
  by_cases az : a = 0
  · rw [az, zero_mul, abs_zero, mul_zero]
    positivity
  have hx := (mul_eq_zero.mp ha).resolve_left az
  have h : 2*L*|a*(2*x-y-z)| ≤ L^2*a^2 + (2*x-y-z)^2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (L*|a|-|2*x-y-z|),
      show L^2 * |a|^2 = L^2*a^2 by rw [sq_abs], sq_abs (2*x-y-z)]
  by_cases h0 : 2*x-y-z=0
  · rw [h0, mul_zero, abs_zero, mul_zero]; positivity
  have h1 : b=0 ∨ c=0 := by
    by_contra! hn
    exact h0 (by rw [hx, (mul_eq_zero.mp hb).resolve_left hn.1,
      (mul_eq_zero.mp hc).resolve_left hn.2]; ring)
  refine h.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) _)
  rcases h1 with e|e
  · rw [e, sub_zero]; exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [e, sub_zero]; exact le_add_of_nonneg_left (sq_nonneg _)

variable {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {μ : Measure X} {ν : Measure G}

def second (x y z : G → X) (F : X → ℝ) (g : G) :=
  2 * F (x g) - F (y g) - F (z g)

def displacement (x y z : G → X) (T : X → ℝ) (g : G) :=
  (T (x g) - T (y g))^2 + (T (x g) - T (z g))^2

theorem local_integral {x y z : G → X} (hx : MeasurePreserving x ν μ)
    (hy : MeasurePreserving y ν μ) (hz : MeasurePreserving z ν μ)
    {T F : X → ℝ} (h : ∀ᵐ a ∂μ, T a * F a = 0)
    (L : ℝ) (hL : 0 ≤ L)
    (hi : Integrable (fun g => T (x g) * second x y z F g) ν)
    (hd : Integrable (displacement x y z T) ν)
    (hs : Integrable (fun g => (second x y z F g)^2) ν) :
    2*L*|∫ g, T (x g) * second x y z F g ∂ν| ≤
      L^2*(∫ g, displacement x y z T g ∂ν) + ∫ g, (second x y z F g)^2 ∂ν := by
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
    (by positivity : 0 ≤ 2*L)).trans ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hd.const_mul _) hs]
  apply integral_mono_ae (hi.abs.const_mul _) ((hd.const_mul _).add hs)
  filter_upwards [hx.quasiMeasurePreserving.ae h, hy.quasiMeasurePreserving.ae h,
    hz.quasiMeasurePreserving.ae h] with g h0 h1 h2
  exact locality_point h0 h1 h2 L

/-- The three required two-point identities are obtained by polarizing
a single angular correlation expansion. For the displacement the
coefficients are four times the test energies. For the mixed difference
they are twice the paired coefficients. For the variance they are the
unscaled energies of F. -/
structure AngleData (d : ℕ) (μ : Measure X) (ν : Measure G)
    (T F : X → ℝ) (l : ℝ) where
  x : G → X
  y : ℕ → G → X
  z : ℕ → G → X
  hx : MeasurePreserving x ν μ
  hy : ∀ i, MeasurePreserving (y i) ν μ
  hz : ∀ i, MeasurePreserving (z i) ν μ
  t : ℕ → ℝ
  ht : ∀ i, t i ∈ Ioc (0:ℝ) (1/8)
  hlim : Tendsto t atTop (𝓝 0)
  hi : ∀ i, Integrable (fun g => T (x g) * second x (y i) (z i) F g) ν
  hd : ∀ i, Integrable (displacement x (y i) (z i) T) ν
  hs : ∀ i, Integrable (fun g => (second x (y i) (z i) F g)^2) ν
  a : ℕ → ℝ
  ha : Summable fun n => |a n|
  da : ∀ i, HasSum (fun n => a n * (1-J d n 0 (1-t i)))
    (∫ g, displacement x (y i) (z i) T g ∂ν)
  b : ℕ → ℝ
  hb : Summable fun n => |b n| * eig d n
  lb : HasSum (fun n => b n * eig d n) (2*l)
  db : ∀ i, HasSum (fun n => b n * (1-J d n 0 (1-t i)))
    (∫ g, T (x g) * second x (y i) (z i) F g ∂ν)
  w : ℕ → ℝ
  hw : ∀ n, 0 ≤ w n
  V : ℝ
  hv : HasSum (fun n => w n * (1+eig d n)^2) V
  dw : ∀ i, HasSum (fun n => w n * symbol d n (t i))
    (∫ g, (second x (y i) (z i) F g)^2 ∂ν)

/-- Locality of the angular generator, without any smoothness
assumption on the zero set. -/
theorem angular_locality (hd : 4 ≤ d) {T F : X → ℝ} {l : ℝ}
    (a : AngleData d μ ν T F l) (h : ∀ᵐ x ∂μ, T x * F x = 0) : l = 0 := by
  have hw := weak_limit hd a.t a.ht a.hlim a.b a.hb _ a.lb _ a.db
  have hc := strong_continuity hd a.t a.ht a.hlim a.a a.ha _ a.da
  have bound (L : ℝ) (hL : 0 ≤ L) :
      2*L*|2*l/((d:ℝ)-1)| ≤ 48*a.V := by
    have hh := (hc.const_mul (L^2)).add_const (48*a.V)
    rw [mul_zero, zero_add] at hh
    refine le_of_tendsto_of_tendsto' (hw.abs.const_mul (2*L)) hh ?_
    intro i
    have ht := (a.ht i).1
    have hi := local_integral a.hx (a.hy i) (a.hz i) h (L*a.t i)
      (mul_nonneg hL ht.le) (a.hi i) (a.hd i) (a.hs i)
    have hs := variance hd (a.ht i) a.hw a.hv (a.dw i)
    simp only [abs_div, abs_of_pos ht]
    apply (mul_le_mul_iff_left₀ (pow_pos ht 2)).mp
    field_simp
    apply (mul_le_mul_iff_left₀ ht).mp
    linarith only [hi, hs]
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  by_contra hn
  have hp : 0 < |2*l/((d:ℝ)-1)| :=
    abs_pos.mpr (div_ne_zero (mul_ne_zero (by norm_num) hn) (by linarith))
  have e := bound ((48*|a.V|+1)/|2*l/((d:ℝ)-1)|) (by positivity)
  rw [mul_assoc, div_mul_cancel₀ _ hp.ne'] at e
  linarith [le_abs_self a.V, abs_nonneg a.V]

/-- Iterate the support conclusion with the test T = A·F_(r+1).
The angular data are evaluated on unrestricted square-integrable
functions, which need not have a sign. Only F₀ and A are nonnegative. -/
theorem local_moments (hd : 4 ≤ d) (ν : Measure G) (A : X → ℝ)
    (F : ℕ → X → ℝ) (c : ℕ → ℝ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ A x ∧ 0 ≤ F 0 x)
    (hi : ∀ r, 2*r ≤ d-2 → Integrable (fun x => A x * F r x) μ)
    (hi2 : ∀ r, 2*r ≤ d-2 → Integrable (fun x => A x * F r x * F r x) μ)
    (hz : ∫ x, A x * F 0 x ∂μ = 0)
    (hr : ∀ r, 2*r ≤ d-2 → HasSum (fun n => c n * D d n 0 * (eig d n)^r)
      (∫ x, A x * F r x ∂μ))
    (hstep : ∀ r, 2*(r+1) ≤ d-2 → Nonempty (AngleData d μ ν
      (fun x => A x * F (r+1) x) (F r) (∫ x, A x * F (r+1) x * F (r+1) x ∂μ))) :
    localMoments d c := by
  have van (r : ℕ) (e : 2*r ≤ d-2) : ∀ᵐ x ∂μ, A x * F r x = 0 := by
    induction r with
    | zero =>
      exact (integral_eq_zero_iff_of_nonneg_ae
        (hn.mono fun _ h => mul_nonneg h.1 h.2) (hi 0 e)).mp hz
    | succ r ih =>
      obtain ⟨a⟩ := hstep r e
      have hs := angular_locality hd a (by
        filter_upwards [ih (by omega)] with x hx
        rw [mul_right_comm, hx, zero_mul])
      have he := (integral_eq_zero_iff_of_nonneg_ae
        (f := fun x => A x * F (r+1) x * F (r+1) x)
        (hn.mono fun x h => by
          change 0 ≤ A x * F (r+1) x * F (r+1) x
          rw [mul_assoc, ← sq]
          exact mul_nonneg h.1 (sq_nonneg _)) (hi2 _ e)).mp hs
      filter_upwards [he] with x hx
      change A x * F (r+1) x * F (r+1) x = 0 at hx
      rcases mul_eq_zero.mp hx with h|h
      · exact h
      · rw [h, mul_zero]
  intro r _ e
  have h := hr r e
  rw [integral_eq_zero_of_ae (van r e)] at h
  exact h

def smooth (d r n : ℕ) : ℝ := D d n 0 * eig d n ^ r
def budget (d r : ℕ) : ℝ := ((d-2).factorial:ℝ) * (d:ℝ)^r

theorem smoothing (hd : 4 ≤ d) {r : ℕ} (hr : 2*r ≤ d-2) (n : ℕ) :
    |smooth d r n| ≤ budget d r := by
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hp := eig_pos hd n
  have he : eig d n ≤ (d:ℝ)*((n:ℝ)+1)^2 := by
    unfold eig
    nlinarith [mul_nonneg (show 0 ≤ (d:ℝ)-1 by linarith) (sq_nonneg (n:ℝ))]
  have hs := Dscale d n 0 hd
  simp only [pow_zero, mul_one, mul_zero] at hs
  have hc := pow_le_pow_left₀ hp he r
  rw [mul_pow, ← pow_mul] at hc
  have hb := pow_le_pow_right₀ (show (1:ℝ) ≤ n+1 by simp) hr
  rw [smooth, abs_mul, abs_pow, abs_of_nonneg hp, budget]
  calc
    _ ≤ |D d n 0| * ((d:ℝ)^r*((n:ℝ)+1)^(d-2)) :=
      mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hb
        (by positivity))) (abs_nonneg _)
    _ = |D d n 0| * ((n:ℝ)+1)^(d-2) * (d:ℝ)^r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)

theorem smooth_succ (d r n : ℕ) : smooth d (r+1) n = smooth d r n * eig d n := by
  simp [smooth, pow_succ, mul_assoc]

theorem smooth_summable (hd : 4 ≤ d) {r : ℕ} (hr : 2*r ≤ d-2)
    {c : ℕ → ℝ} (hc : Summable fun n => |c n|) :
    Summable (fun n => c n * smooth d r n) := by
  refine Summable.of_norm_bounded (hc.mul_right (budget d r)) ?_
  intro n
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (smoothing hd hr n) (abs_nonneg _)

theorem smooth_mixed (hd : 4 ≤ d) {r : ℕ} (hr : 2*(r+1) ≤ d-2)
    {c : ℕ → ℝ} (hc : Summable fun n => |c n|) :
    Summable (fun n => |2 * (c n * smooth d r n)| * eig d n) := by
  have h := (smooth_summable hd hr hc).norm.mul_left 2
  refine h.congr (fun n => ?_)
  simp only [Real.norm_eq_abs, smooth_succ, abs_mul, abs_of_nonneg (eig_pos hd n),
    abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  ring

theorem smooth_energy (hd : 4 ≤ d) {r : ℕ} (hr : 2*(r+1) ≤ d-2)
    {c : ℕ → ℝ} (hc : Summable fun n => |c n|) :
    Summable (fun n => (c n * smooth d r n ^ 2) * (1+eig d n)^2) := by
  refine Summable.of_norm_bounded
    (hc.mul_right ((budget d r + budget d (r+1))^2)) ?_
  intro n
  rw [Real.norm_eq_abs, mul_assoc, ← mul_pow, abs_mul, abs_of_nonneg (sq_nonneg (smooth d r n * (1 + eig d n)))]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := smoothing hd (by omega : 2*r ≤ d-2) n
  have h' := smoothing hd hr n
  rw [mul_add, mul_one, ← smooth_succ]
  have he := (abs_add_le (smooth d r n) (smooth d (r+1) n)).trans
    (add_le_add h h')
  exact sq_le_sq.mpr (he.trans (le_abs_self _))

/-- Bookkeeping for linear combinations of two-point correlations. -/
structure Moment (ν : Measure G) (c : ℕ → ℝ) (f : G → ℝ) : Prop where
  int : Integrable f ν
  sum : HasSum c (∫ g, f g ∂ν)

namespace Moment
variable {c b : ℕ → ℝ} {f h : G → ℝ}

theorem add (a : Moment ν c f) (a' : Moment ν b h) :
    Moment ν (fun n => c n+b n) (fun g => f g+h g) := by
  refine ⟨a.int.add a'.int, ?_⟩
  rw [integral_add a.int a'.int]
  exact a.sum.add a'.sum

theorem sub (a : Moment ν c f) (a' : Moment ν b h) :
    Moment ν (fun n => c n-b n) (fun g => f g-h g) := by
  refine ⟨a.int.sub a'.int, ?_⟩
  rw [integral_sub a.int a'.int]
  exact a.sum.sub a'.sum

theorem smul (a : Moment ν c f) (r : ℝ) :
    Moment ν (fun n => r*c n) (fun g => r*f g) := by
  refine ⟨a.int.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact a.sum.mul_left r

theorem congr (a : Moment ν c f) (hc : ∀ n, c n = b n) (hf : ∀ x, f x = h x) :
    Moment ν b h := by rwa [← funext hc, ← funext hf]

theorem map {x : G → X} {q : X → ℝ} (a : Moment μ c q) (hx : MeasurePreserving x ν μ) :
    Moment ν c (fun g => q (x g)) := by
  refine ⟨hx.integrable_comp_of_integrable a.int, ?_⟩
  rw [← integral_map hx.measurable.aemeasurable
    (show AEStronglyMeasurable q (ν.map x) by rw [hx.map_eq]; exact a.int.aestronglyMeasurable),
    hx.map_eq]
  exact a.sum
end Moment

structure Triple (μ : Measure X) (ν : Measure G) where
  x : G → X
  y : ℕ → G → X
  z : ℕ → G → X
  hx : MeasurePreserving x ν μ
  hy : ∀ i, MeasurePreserving (y i) ν μ
  hz : ∀ i, MeasurePreserving (z i) ν μ
  t : ℕ → ℝ
  ht : ∀ i, t i ∈ Ioc (0:ℝ) (1/8)
  hlim : Tendsto t atTop (𝓝 0)

def Pair (d : ℕ) (ν : Measure G) (x y : G → X) (t : ℝ)
    (T F : X → ℝ) (c : ℕ → ℝ) :=
  Moment ν (fun n => c n * J d n 0 t) (fun g => T (x g) * F (y g))

structure Near (d : ℕ) (u : Triple μ ν) (T F : X → ℝ) (c : ℕ → ℝ) : Prop where
  diag : Moment μ c (fun a => T a * F a)
  plus : ∀ i, Pair d ν u.x (u.y i) (1-u.t i) T F c
  minus : ∀ i, Pair d ν u.x (u.z i) (1-u.t i) T F c

variable {u : Triple μ ν} {T F : X → ℝ} {c : ℕ → ℝ}

theorem disp_identity (a : Near d u T T c) (i : ℕ) :
    Moment ν (fun n => 4*c n * (1-J d n 0 (1-u.t i)))
      (displacement u.x (u.y i) (u.z i) T) := by
  have xy : Moment ν _ _ := a.plus i
  have xz : Moment ν _ _ := a.minus i
  have e := ((((a.diag.map u.hx).smul 2).add (a.diag.map (u.hy i))).add
      (a.diag.map (u.hz i))).sub ((xy.add xz).smul 2)
  exact e.congr (fun n => by ring) (fun g => by unfold displacement; ring)

theorem mixed_identity (a : Near d u T F c) (i : ℕ) :
    Moment ν (fun n => 2*c n * (1-J d n 0 (1-u.t i)))
      (fun g => T (u.x g) * second u.x (u.y i) (u.z i) F g) := by
  have e := (((a.diag.map u.hx).smul 2).sub (a.plus i)).sub (a.minus i)
  exact e.congr (fun n => by ring) (fun g => by unfold second; ring)

theorem square_identity (a : Near d u F F c) (i : ℕ)
    (b : Pair d ν (u.y i) (u.z i) (1-4*u.t i*(1-u.t i)) F F c) :
    Moment ν (fun n => c n * symbol d n (u.t i))
      (fun g => second u.x (u.y i) (u.z i) F g ^ 2) := by
  have xy : Moment ν _ _ := a.plus i
  have xz : Moment ν _ _ := a.minus i
  have yz : Moment ν _ _ := b
  have e := (((((a.diag.map u.hx).smul 4).add (a.diag.map (u.hy i))).add
      (a.diag.map (u.hz i))).sub ((xy.add xz).smul 4)).add (yz.smul 2)
  exact e.congr (fun n => by unfold symbol; ring) (fun g => by unfold second; ring)
def small (i : ℕ) := Frame.t (i+1) / 4
theorem small_mem (i : ℕ) : small i ∈ Ioc (0:ℝ) (1/8) := by
  unfold small
  constructor
  · linarith [(Frame.t_pos i).1]
  · linarith [(Frame.t_pos i).2]

open scoped PaperOne.Frame
def orbit (hd : 4 ≤ d) : Triple (Frame.sphereLaw hd) (Frame.tripleLaw d) where
  x := Frame.center hd
  y i := Frame.plus hd (small_mem i)
  z i := Frame.minus hd (small_mem i)
  hx := Frame.center_mp hd
  hy i := Frame.plus_mp hd (small_mem i)
  hz i := Frame.minus_mp hd (small_mem i)
  t := small
  ht := small_mem
  hlim := by
    have h := Frame.t_lim.div_const 4
    rw [zero_div] at h
    exact h

/-- Ordinary pair expansion. The diagonal is a genuine diagonal,
so for self-pairing the test must be a function of a ray. -/
structure Correlation (hd : 4 ≤ d) (T F : Pure d → ℝ) (c : ℕ → ℝ) : Prop where
  diag : Moment (Frame.sphereLaw hd) c (fun a => T a * F a)
  pair : ∀ s (hs : s ∈ Icc (0:ℝ) 1), Moment (Frame.pairLaw hd s hs)
    (fun n => c n * J d n 0 s) (fun p => T p.1 * F p.2)

theorem Correlation.near {hd : 4 ≤ d} {R S : Pure d → ℝ}
    (a : Correlation hd R S c) : Near d (orbit hd) R S c where
  diag := a.diag
  plus i := (a.pair _ (Frame.one_mem (small_mem i))).map (Frame.center_plus hd (small_mem i))
  minus i := (a.pair _ (Frame.one_mem (small_mem i))).map (Frame.center_minus hd (small_mem i))

theorem Correlation.square {hd : 4 ≤ d} {R : Pure d → ℝ}
    (a : Correlation hd R R c) (i : ℕ) :
    Moment (Frame.tripleLaw d) (fun n => c n * symbol d n (small i))
      (fun g => second (orbit hd).x ((orbit hd).y i) ((orbit hd).z i) R g ^ 2) := by
  exact square_identity a.near i
    ((a.pair _ (Frame.two_mem (small_mem i))).map (Frame.plus_minus hd (small_mem i)))

theorem angle_data (hd : 4 ≤ d) {r : ℕ} (hr : 2*(r+1) ≤ d-2)
    {R S : Pure d → ℝ} {a b w : ℕ → ℝ} {l : ℝ}
    (ha : Correlation hd R R a)
    (hb : Correlation hd R S (fun n => b n * smooth d r n))
    (hw : Correlation hd S S (fun n => w n * smooth d r n ^ 2))
    (hb' : Summable (fun n => |b n|)) (hw' : Summable (fun n => |w n|))
    (hn : ∀ n, 0 ≤ w n)
    (hl : HasSum (fun n => b n * smooth d (r+1) n) l) :
    Nonempty (AngleData d (Frame.sphereLaw hd) (Frame.tripleLaw d) R S l) := by
  refine ⟨{
    x := (orbit hd).x, y := (orbit hd).y, z := (orbit hd).z
    hx := (orbit hd).hx, hy := (orbit hd).hy, hz := (orbit hd).hz
    t := small, ht := small_mem, hlim := (orbit hd).hlim
    hi := fun i => (mixed_identity hb.near i).int
    hd := fun i => (disp_identity ha.near i).int
    hs := fun i => (hw.square i).int
    a := fun n => 4 * a n
    ha := by
      simpa only [Real.norm_eq_abs] using (ha.diag.sum.summable.mul_left 4).norm
    da := fun i => (disp_identity ha.near i).sum
    b := fun n => 2 * (b n * smooth d r n)
    hb := smooth_mixed hd hr hb'
    lb := (hl.mul_left 2).congr_fun (fun n => by rw [smooth_succ]; ring)
    db := fun i => (mixed_identity hb.near i).sum
    w := fun n => w n * smooth d r n ^ 2
    hw := fun n => mul_nonneg (hn n) (sq_nonneg _)
    V := _
    hv := (smooth_energy hd hr hw').hasSum
    dw := fun i => (hw.square i).sum
  }⟩


/-- Data at one step of angular smoothing: only ordinary correlations
of the test and level functions. The unweighted coefficient sequences
are those of the test against itself, the test against the original
decoder, and the decoder against itself. -/
structure LevelPairs (hd : 4 ≤ d) (r : ℕ) (A F G : Pure d → ℝ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  w : ℕ → ℝ
  hb' : Summable fun n => |b n|
  hw' : Summable fun n => |w n|
  hn : ∀ n, 0 ≤ w n
  ha : Correlation hd (fun x => A x * G x) (fun x => A x * G x) a
  hb : Correlation hd (fun x => A x * G x) F (fun n => b n * smooth d r n)
  hw : Correlation hd F F (fun n => w n * smooth d r n ^ 2)
  hl : Moment (Frame.sphereLaw hd) (fun n => b n * smooth d (r+1) n)
    (fun x => A x * G x * G x)

/-- Locality for actual complex unit vectors with the Haar laws. No
geometric estimates or assumptions on weak derivatives are required. -/
theorem haar_locality (hd : 4 ≤ d) (A : Pure d → ℝ)
    (F : ℕ → Pure d → ℝ) (coeff : ℕ → ℝ)
    (hn : ∀ᵐ x ∂Frame.sphereLaw hd, 0 ≤ A x ∧ 0 ≤ F 0 x)
    (hz : ∫ x, A x * F 0 x ∂Frame.sphereLaw hd = 0)
    (hs : ∀ r, 2*r ≤ d-2 →
      Moment (Frame.sphereLaw hd) (fun n => coeff n * smooth d r n) (fun x => A x * F r x))
    (hp : ∀ r, 2*(r+1) ≤ d-2 → Nonempty (LevelPairs hd r A (F r) (F (r+1)))) :
    localMoments d coeff := by
  have vanish (r : ℕ) (e : 2*r ≤ d-2) :
      ∀ᵐ x ∂Frame.sphereLaw hd, A x * F r x = 0 := by
    induction r with
    | zero =>
      exact (integral_eq_zero_iff_of_nonneg_ae (hn.mono fun _ h => mul_nonneg h.1 h.2)
        (hs 0 e).int).mp hz
    | succ r ih =>
      obtain ⟨p⟩ := hp r e
      obtain ⟨a⟩ := angle_data hd e p.ha p.hb p.hw p.hb' p.hw' p.hn p.hl.sum
      have hh := angular_locality hd a (by
        filter_upwards [ih (by omega)] with x hx
        rw [mul_right_comm, hx, zero_mul])
      have he := (integral_eq_zero_iff_of_nonneg_ae
        (f := fun x => A x * F (r+1) x * F (r+1) x)
        (hn.mono fun x h => by
          change 0 ≤ A x * F (r+1) x * F (r+1) x
          rw [mul_assoc, ← sq]
          exact mul_nonneg h.1 (sq_nonneg _)) p.hl.int).mp hh
      filter_upwards [he] with x hx
      change A x * F (r+1) x * F (r+1) x = 0 at hx
      rcases mul_eq_zero.mp hx with h|h
      · exact h
      · rw [h, mul_zero]
  intro r _ e
  have h := (hs r e).sum
  rw [integral_eq_zero_of_ae (vanish r e)] at h
  exact h.congr_fun fun n => by rw [smooth, mul_assoc]

end PaperOne.Radial
end
end

section
-- Charts
open Finset
noncomputable section
namespace PaperOne.Charts

variable {n N R : ℕ}

/-- One grid coordinate is a pair of real interval indices. -/
abbrev Point (N : ℕ) := Fin N × Fin N
abbrev Grid (n N : ℕ) := Fin (n+1) → Point N

def lattice (p : Point N) : ℂ :=
  ⟨(p.1.val : ℝ), (p.2.val : ℝ)⟩

def residue (hr : 0 < R) (p : Point N) : Point R :=
  (⟨p.1.val % R, Nat.mod_lt _ hr⟩, ⟨p.2.val % R, Nat.mod_lt _ hr⟩)

theorem separated {i j : ℕ} (he : i % R = j % R) (hne : i ≠ j) :
    (R:ℝ) ≤ |(i:ℝ) - j| := by
  have aux (a b : ℕ) (e : a % R = b % R) (h : a < b) :
      (R:ℝ) ≤ (b:ℝ) - a := by
    have dv := (Nat.modEq_iff_dvd.mp (show a ≡ b [MOD R] from e))
    have dn : R ∣ b-a := by
      exact_mod_cast (show (R:ℤ) ∣ ((b-a:ℕ):ℤ) by rw [Int.natCast_sub h.le]; exact dv)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h) dn
    rw [le_sub_iff_add_le]
    exact_mod_cast Nat.add_le_of_le_sub h.le hle
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm]; exact (aux i j he h).trans (le_abs_self _)
  · exact (aux j i he.symm h).trans (le_abs_self _)

theorem separated_pair {p q : Point N} (hr : 0 < R) (he : residue hr p = residue hr q)
    (hne : p ≠ q) : (R:ℝ) ≤ ‖lattice p - lattice q‖ := by
  by_cases h : p.1.val = q.1.val
  · have h' : p.2.val ≠ q.2.val := fun e => hne (Prod.ext (Fin.ext h) (Fin.ext e))
    exact (separated (congrArg (fun v : Point R => v.2.val) he) h').trans
      (Complex.abs_im_le_norm (lattice p - lattice q))
  · exact (separated (congrArg (fun v : Point R => v.1.val) he) h).trans
      (Complex.abs_re_le_norm (lattice p - lattice q))

def affine (a : ℂ) (y z : Fin (n+1) → ℂ) : ℂ :=
  a + ∑ k, y k * z k

/-- A tube hitting the box forces a pivot uniformly away from zero.
The normalization allows the chart's constant coefficient to dominate. -/
theorem pivot (a : ℂ) (y z : Fin (n+1) → ℂ)
    (hy : ‖a‖^2 + ∑ i, ‖y i‖^2 = 1) (hz : ∀ i, ‖z i‖ ≤ 2)
    (ha : ‖affine a y z‖ ≤ 1/2) :
    ∃ i, 1 ≤ 6*((n:ℝ)+1)*‖y i‖ := by
  have sn : 0 ≤ ∑ i, ‖y i‖^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have sa : ‖a‖^2 ≤ ‖a‖ := by nlinarith [norm_nonneg a]
  have sy : (∑ i, ‖y i‖^2) ≤ ∑ i, ‖y i‖ := by
    apply sum_le_sum
    intro i _
    have hh := single_le_sum (s := univ) (f := fun k => ‖y k‖^2)
      (fun k _ => sq_nonneg _) (mem_univ i)
    nlinarith [sq_nonneg ‖a‖, norm_nonneg (y i)]
  have am : ‖a‖ ≤ 1/2 + 2*∑ i, ‖y i‖ := by
    calc
      _ = ‖affine a y z - ∑ i, y i * z i‖ := by simp [affine]
      _ ≤ _ := by
        refine (norm_sub_le _ _).trans (add_le_add ha ?_)
        rw [mul_sum]
        refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro i _
        rw [norm_mul, mul_comm (2:ℝ)]
        exact mul_le_mul_of_nonneg_left (hz i) (norm_nonneg _)
  by_contra! h
  have hsum := sum_lt_sum_of_nonempty (s := univ) univ_nonempty
    (fun i _ => h i)
  rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  nlinarith [mul_le_mul_of_nonneg_left
    (show 1 ≤ 6 * ∑ i, ‖y i‖ by linarith) (show 0 ≤ (n:ℝ)+1 by positivity)]

/-- The offset is shared across cells for a fixed tensor node. -/
def node (h : ℝ) (offset : Fin (n+1) → ℂ) (cell : Grid n N) (i : Fin (n+1)) :=
  offset i + (h:ℂ) * lattice (cell i)

def radius (n : ℕ) (K : ℝ) : ℕ := ⌈12*((n:ℝ)+1)*K⌉₊ + 1

theorem radius_pos (n : ℕ) (K : ℝ) : 0 < radius n K := Nat.succ_pos _

theorem tube_unique (a : ℂ) (y offset : Fin (n+1) → ℂ) (i : Fin (n+1))
    (hi : 1 ≤ 6*((n:ℝ)+1)*‖y i‖) {h K : ℝ} (hh : 0 < h) (hk : 0 ≤ K)
    (c e : Grid n N)
    (hc : ‖affine a y (node h offset c)‖ ≤ K*h)
    (he : ‖affine a y (node h offset e)‖ ≤ K*h)
    (hn : ∀ j, i ≠ j → c j = e j)
    (hm : residue (radius_pos n K) (c i) = residue (radius_pos n K) (e i)) :
    c = e := by
  have eq : affine a y (node h offset c) - affine a y (node h offset e) =
      y i * ((h:ℂ) * (lattice (c i) - lattice (e i))) := by
    unfold affine
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_eq_single i]
    · simp only [node]; ring
    · intro j _ hj
      simp [node, hn j hj.symm]
    · simp
  have near := (norm_sub_le _ _).trans (add_le_add hc he)
  rw [eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] at near
  funext j
  by_cases hji : i = j
  · subst j
    by_contra hne
    have hg := separated_pair (radius_pos n K) hm hne
    have hr : 12*((n:ℝ)+1)*K < (radius n K : ℝ) := by
      unfold radius
      push_cast
      linarith [Nat.le_ceil (12*((n:ℝ)+1)*K)]
    have hy : 0 < ‖y i‖ := by
      by_contra! hbad
      nlinarith [norm_nonneg (y i)]
    have hbig : 2*K < ‖y i‖ * ‖lattice (c i) - lattice (e i)‖ := by
      have h1 := mul_lt_mul_of_pos_left (hr.trans_le hg) hy
      have h2 := mul_le_mul_of_nonneg_right hi hk
      nlinarith
    nlinarith [mul_lt_mul_of_pos_right hbig hh]
  · exact hn _ hji

/-- A label includes a parent grid cell and a bounded-size payload V
(child and control). Each dark label may use a different witness node U. -/
theorem tube_count {U V : Type*} [Fintype U] [Fintype V]
    (a : ℂ) (y : Fin (n+1) → ℂ) (hy : ‖a‖^2 + ∑ i, ‖y i‖^2 = 1)
    (offset : U → Fin (n+1) → ℂ)
    {h K : ℝ} (hh : 0 < h) (hk : 0 ≤ K) (hsmall : K*h ≤ 1/2)
    (s : Finset (Grid n N × V))
    (hd : ∀ l ∈ s, ∃ u, (∀ i, ‖node h (offset u) l.1 i‖ ≤ 2) ∧
      ‖affine a y (node h (offset u) l.1)‖ ≤ K*h) :
    s.card ≤ Fintype.card U * Fintype.card V * (radius n K)^2 * N^(2*n) := by
  classical
  by_cases empty : s = ∅
  · simp [empty]
  obtain ⟨l,hl⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨w,hz,hw⟩ := hd l hl
  obtain ⟨i,hi⟩ := pivot a y (node h (offset w) l.1) hy hz (hw.trans hsmall)
  choose u hu using (fun l : ↥s => hd l.val l.property)
  let f : ↥s → U × V × Point (radius n K) × (Fin n → Point N) := fun l =>
    (u l, l.val.2, residue (radius_pos n K) (l.val.1 i), fun j => l.val.1 (i.succAbove j))
  have inj : Function.Injective f := by
    intro b c eq
    simp only [f, Prod.mk.injEq] at eq
    obtain ⟨eu, ev, em, ek⟩ := eq
    have e := (hu b).2
    rw [eu] at e
    apply Subtype.ext
    apply Prod.ext _ ev
    apply tube_unique a y (offset (u c)) i hi hh hk b.val.1 c.val.1 e (hu c).2 _ em
    intro j hne
    obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq hne.symm
    rw [← hr]
    exact congrFun ek r
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe] at bound
  simp only [Point, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at bound
  exact bound.trans (le_of_eq (by rw [pow_mul, sq, sq]; ring))

/-- Control positions zero, half and one on each real axis. -/
abbrev Control (n : ℕ) := Grid n 3
abbrev Payload (n : ℕ) := Grid n 2 × Control n

def greville (origin : Fin (n+1) → ℂ) (h : ℝ) (u : Control n) (i : Fin (n+1)) : ℂ :=
  origin i + ((h/2 : ℝ):ℂ) * lattice (u i)

def box (origin : Fin (n+1) → ℂ) (h : ℝ) (N : ℕ) : Prop :=
  ∀ i, -1 ≤ (origin i).re ∧ (origin i).re + h*N ≤ 1 ∧
    -1 ≤ (origin i).im ∧ (origin i).im + h*N ≤ 1

theorem on_axis {o h : ℝ} (ho : -1 ≤ o) (he : o + h*N ≤ 1) (hh : 0 < h)
    (u : Fin 3) (p : Fin N) :
    |o + h/2*u.val + h*p.val| ≤ 1 := by
  have hu : (u.val:ℝ) ≤ 2 := by exact_mod_cast (by omega : u.val ≤ 2)
  have hp : (p.val:ℝ) + 1 ≤ N := by exact_mod_cast p.isLt
  rw [abs_le]
  constructor
  · nlinarith [show 0 ≤ h/2*u.val by positivity, show 0 ≤ h*p.val by positivity]
  · nlinarith [mul_le_mul_of_nonneg_left hp hh.le, mul_le_mul_of_nonneg_left hu hh.le]

theorem greville_norm {origin : Fin (n+1) → ℂ} {h : ℝ} (hh : 0 < h)
    (hb : box origin h N) (u : Control n) (c : Grid n N) (i : Fin (n+1)) :
    ‖node h (greville origin h u) c i‖ ≤ 2 := by
  obtain ⟨hl,hr,hd,ht⟩ := hb i
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [node, greville, lattice, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  linarith [on_axis hl hr hh (u i).1 (c i).1, on_axis hd ht hh (u i).2 (c i).2]

def mids (p : Point 3) : ℝ :=
  (if p.1.val = 1 then 1 else 0) + (if p.2.val = 1 then 1 else 0)

theorem mids_bounds (p : Point 3) : 0 ≤ mids p ∧ mids p ≤ 2 := by
  unfold mids
  split_ifs <;> norm_num

def denom (z : Fin (n+1) → ℂ) (u : Control n) (h : ℝ) : ℝ :=
  1 + ∑ i, ‖z i‖^2 - h^2/4 * ∑ i, mids (u i)

def ctrl (a : ℂ) (y z : Fin (n+1) → ℂ) (u : Control n) (h τ : ℝ) : ℝ :=
  τ * (‖affine a y z‖^2 - h^2/4 * ∑ i, mids (u i)*‖y i‖^2) / denom z u h

def width (n : ℕ) (G : ℝ) := Real.sqrt (G * (1+4*((n:ℝ)+1)) + 1)

theorem norm_bounds {z : Fin (n+1) → ℂ} (u : Control n) {h : ℝ}
    (hh : h^2*((n:ℝ)+1) ≤ 1) (hz : ∀ i, ‖z i‖ ≤ 2) :
    1/2 ≤ denom z u h ∧ denom z u h ≤ 1 + 4*((n:ℝ)+1) := by
  have hl := sum_nonneg (s := univ) (fun i _ => (mids_bounds (u i)).1)
  have hu := sum_le_sum (s := univ) (fun i _ => (mids_bounds (u i)).2)
  have sl := sum_nonneg (s := univ) (fun i _ => sq_nonneg ‖z i‖)
  have su := sum_le_sum (s := univ)
    (fun i _ => show ‖z i‖^2 ≤ 4 by nlinarith [hz i, norm_nonneg (z i)])
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hu su
  push_cast at hu su
  unfold denom
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg h)]
  · nlinarith [mul_nonneg (sq_nonneg h) hl]

theorem dark_node (a : ℂ) (y z : Fin (n+1) → ℂ) (u : Control n)
    (hy : ‖a‖^2 + ∑ i, ‖y i‖^2 = 1) (hz : ∀ i, ‖z i‖ ≤ 2)
    {h τ G : ℝ} (hh : 0 < h) (hs : h^2*((n:ℝ)+1) ≤ 1) (ht : 0 < τ)
    (hg : 0 ≤ G) (low : ctrl a y z u h τ < G*τ*h^2) :
    ‖affine a y z‖ ≤ width n G*h := by
  obtain ⟨hl,hu⟩ := norm_bounds u hs hz
  have h1 : (∑ i, mids (u i) * ‖y i‖^2) ≤ 2 := by
    have hp := sum_le_sum (s := univ) (fun i _ =>
      mul_le_mul_of_nonneg_right (mids_bounds (u i)).2 (sq_nonneg ‖y i‖))
    rw [← mul_sum] at hp
    nlinarith [sq_nonneg ‖a‖]
  unfold ctrl at low
  have hu' := (div_lt_iff₀ (show 0 < denom z u h by linarith)).mp low
  rw [show G*τ*h^2*denom z u h = τ*(G*h^2*denom z u h) by ring] at hu'
  have he := (mul_lt_mul_iff_right₀ ht).mp hu'
  have hw : 0 ≤ width n G := Real.sqrt_nonneg _
  have hsquare : width n G ^ 2 = G * (1+4*((n:ℝ)+1)) + 1 :=
    Real.sq_sqrt (by positivity)
  have hf : ‖affine a y z‖^2 ≤ (width n G * h)^2 := by
    rw [mul_pow, hsquare]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg h),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ G*h^2 by positivity)]
  nlinarith [mul_nonneg hw hh.le, norm_nonneg (affine a y z)]

abbrev Label (n N : ℕ) := Grid n N × Payload n

def budget (n : ℕ) (G : ℝ) :=
  Fintype.card (Control n) * Fintype.card (Payload n) * (radius n (width n G))^2

def parent (a : ℂ) (y origin : Fin (n+1) → ℂ) (h τ : ℝ)
    (cell : Grid n N) (u : Control n) :=
  ctrl a y (node h (greville origin h u) cell) u h τ

/-- Decoder increment for one nonreference outcome after normalized subdivision.
The parent mesh is h and the child mesh is h/2. -/
def increment (a : ℂ) (y origin : Fin (n+1) → ℂ) (h τ G : ℝ)
    (W : Label n N → Control n → ℝ) (l : Label n N) :=
  let p := parent a y origin h τ l.1
  let g := G * τ * (h/2)^2
  (max ((∑ u, W l u * p u) - g) 0 - (∑ u, W l u * max (p u - 4*g) 0)) /
    (6 * G * (n+2:ℝ) * (h/2)^2)

/-- The complex dimension is n+2. Only two real interval indices are
removed. The bound is uniform in the unit direction and rank-one weight,
with the payload including every child and every quadratic control. -/
theorem sparse_increment (a : ℂ) (y origin : Fin (n+1) → ℂ)
    (hy : ‖a‖^2 + ∑ i, ‖y i‖^2 = 1)
    {h τ G : ℝ} (hh : 0 < h) (hs : h^2*((n:ℝ)+1) ≤ 1) (ht : 0 < τ)
    (hg : 0 < G) (small : width n G*h ≤ 1/2) (hb : box origin h N)
    (W : Label n N → Control n → ℝ) (hw : ∀ l u, 0 ≤ W l u)
    (hw1 : ∀ l, ∑ u, W l u = 1) :
    (univ.filter (fun l => increment a y origin h τ G W l ≠ τ / (2*(n+2:ℝ)))).card
      ≤ budget n G * N^(2*n) := by
  apply tube_count a y hy (greville origin h) hh (Real.sqrt_nonneg _) small
  intro l hl
  have he := (mem_filter.mp hl).2
  have lo : ∃ u, parent a y origin h τ l.1 u < G*τ*h^2 := by
    by_contra! bright
    apply he
    unfold increment
    dsimp only
    have high (u) : 4*(G*τ*(h/2)^2) ≤ parent a y origin h τ l.1 u := by
      linarith [bright u]
    rw [bright_saturation _ _ (hw l) (hw1 l) _ (by positivity) high]
    field_simp
    ring
  obtain ⟨u, hu⟩ := lo
  have hz := greville_norm hh hb u l.1
  exact ⟨u,hz,dark_node a y _ u hy hz hh hs ht hg.le hu⟩

/-- The public bucket count is independent of the measurement, including
of the number of nonreference outcomes. -/
def buckets (n : ℕ) (G : ℝ) (N : ℕ) := 3 * budget n G * N^(2*n) + 1

theorem dyadic_cost (n : ℕ) (G : ℝ) (r : ℕ) :
    buckets n G (2^r) ≤ (3 * budget n G + 1) * (4^n)^r := by
  have e : ((2:ℕ)^r)^(2*n) = (4^n)^r := by
    rw [← pow_mul, Nat.mul_comm r, pow_mul 2 (2*n) r, pow_mul]
    norm_num
  unfold buckets
  rw [e, add_mul, one_mul]
  exact Nat.add_le_add_left (show 1 ≤ ((4:ℕ)^n)^r from Nat.one_le_iff_ne_zero.mpr (by positivity)) _

set_option synthInstance.maxSize 2048 in
theorem bucket_exact (a : ℂ) (y origin : Fin (n+1) → ℂ)
    (hy : ‖a‖^2 + ∑ i, ‖y i‖^2 = 1)
    {h τ G : ℝ} (hh : 0 < h) (hs : h^2*((n:ℝ)+1) ≤ 1) (ht : 0 < τ)
    (hg : 0 < G) (small : width n G*h ≤ 1/2) (hb : box origin h N)
    (W : Label n N → Control n → ℝ) (hw : ∀ l u, 0 ≤ W l u)
    (hw1 : ∀ l, ∑ u, W l u = 1)
    (i : Label n N) (hi : increment a y origin h τ G W i ∈ Set.Icc 0 (τ / (2*(n+2:ℝ)))) :
    (∫ u in Set.Icc (0:ℝ) 1, ∑ F : Label n N → Fin (buckets n G N),
      Compress.weight F * (2*(τ / (2*(n+2:ℝ))) * Compress.accept F
        (Compress.dark (increment a y origin h τ G W) (τ / (2*(n+2:ℝ))) u) (F i))) =
      increment a y origin h τ G W i := by
  apply Compress.exact_hash _ _ (by positivity) hi (Nat.succ_pos _)
  have hcard := sparse_increment a y origin hy hh hs ht hg small hb W hw hw1
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 3 hcard).trans (Nat.le_succ _)

theorem close_nodes {origin : Fin (n+1) → ℂ} {h : ℝ} (hh : 0 < h)
    (u v : Control n) (c : Grid n N) (i : Fin (n+1)) :
    ‖node h (greville origin h u) c i - node h (greville origin h v) c i‖ ≤ 2*h := by
  have ax (p q : Fin 3) : |h/2*p.val - h/2*q.val| ≤ h := by
    have hp : (p.val:ℝ) ≤ 2 := by exact_mod_cast (by omega : p.val ≤ 2)
    have hq : (q.val:ℝ) ≤ 2 := by exact_mod_cast (by omega : q.val ≤ 2)
    rw [abs_le]
    constructor <;> nlinarith [show 0 ≤ h*p.val by positivity, show 0 ≤ h*q.val by positivity]
  simp only [node, greville, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [lattice, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
  linarith [ax (u i).1 (v i).1, ax (u i).2 (v i).2]

theorem close_denoms {z w : Fin (n+1) → ℂ} {h : ℝ} (u v : Control n)
    (hh : 0 < h) (hs : h^2*((n:ℝ)+1) ≤ 1) (small : h*((n:ℝ)+1) ≤ 1/128)
    (hz : ∀ i, ‖z i‖ ≤ 2) (hw : ∀ i, ‖w i‖ ≤ 2)
    (close : ∀ i, ‖z i - w i‖ ≤ 2*h) :
    denom w v h ≤ 5/4 * denom z u h := by
  have h1 (i) : ‖w i‖^2 ≤ ‖z i‖^2 + 8*h := by
    have h2 := norm_sub_norm_le (w i) (z i)
    rw [norm_sub_rev] at h2
    have h3 := h2.trans (close i)
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ ‖w i‖+‖z i‖ by positivity)
    nlinarith [hw i, hz i, mul_le_mul_of_nonneg_left (add_le_add (hw i) (hz i)) hh.le]
  have hu := sum_le_sum (s := univ) (fun i _ => (mids_bounds (u i)).2)
  have hv := sum_nonneg (s := univ) (fun i _ => (mids_bounds (v i)).1)
  have hm := sum_le_sum (s := univ) (fun i _ => h1 i)
  rw [sum_add_distrib] at hm
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hu hm
  push_cast at hu hm
  have hd := (norm_bounds u hs hz).1
  have hle : h ≤ 1 := by nlinarith [show 0 ≤ h*n by positivity]
  have hsm := mul_le_mul_of_nonneg_left small hh.le
  unfold denom at *
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg h), mul_nonneg (sq_nonneg h) hv]

theorem close_affine {a : ℂ} {y z w : Fin (n+1) → ℂ}
    (hy : ‖a‖^2 + ∑ i, ‖y i‖^2 = 1) {h : ℝ}
    (close : ∀ i, ‖z i - w i‖ ≤ 2*h) :
    ‖affine a y z‖ - ‖affine a y w‖ ≤ 2*h*((n:ℝ)+1) := by
  refine (norm_sub_norm_le _ _).trans ?_
  unfold affine
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  have hp (i) : ‖y i * z i - y i * w i‖ ≤ 2*h := by
    have hi := single_le_sum (s := univ) (f := fun k => ‖y k‖^2)
      (fun k _ => sq_nonneg _) (mem_univ i)
    have he : ‖y i‖ ≤ 1 := by nlinarith [sq_nonneg ‖a‖]
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (close i)
  have hm := sum_le_sum (s := univ) (fun i _ => hp i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
  push_cast at hm
  exact (norm_sum_le _ _).trans (by linarith)

theorem bright_scalar {α β D E m G h r s : ℝ}
    (hb : G*h^2*D < α^2 - h^2/4*r) (hr : 0 ≤ r) (hs : s ≤ 2)
    (hd : 1/2 ≤ D) (he : E ≤ 5/4*D) (hm : 1 ≤ m) (hg : 512*m^2 ≤ G)
    (hab : α-β ≤ 2*h*m) (ha : 0 ≤ α) (hh : 0 < h) :
    G*h^2/2*E ≤ β^2 - h^2/4*s := by
  have hg' : 0 < G := by nlinarith
  have h1 : 256*(h*m)^2 ≤ G*h^2*D := by
    nlinarith [mul_le_mul_of_nonneg_right hg (sq_nonneg h),
      mul_le_mul_of_nonneg_left hd (show 0 ≤ G*h^2 by positivity)]
  have h2 : G*h^2*D < α^2 := by nlinarith [mul_nonneg (sq_nonneg h) hr]
  have h3 : 16*(h*m) ≤ α := by nlinarith
  have h4 : 7/8*α ≤ β := by linarith
  have h5 := pow_le_pow_left₀ (show 0 ≤ 7/8*α by positivity) h4 2
  have h6 : h^2 ≤ (h*m)^2 := by
    exact pow_le_pow_left₀ hh.le (le_mul_of_one_le_right hh.le hm) 2
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg h),
    mul_le_mul_of_nonneg_left he (show 0 ≤ G*h^2 by positivity)]

theorem bright_ctrl {a : ℂ} {y z w : Fin (n+1) → ℂ} (u v : Control n)
    (hy : ‖a‖^2 + ∑ i, ‖y i‖^2 = 1) {h G τ : ℝ}
    (hh : 0 < h) (hs : h^2*((n:ℝ)+1) ≤ 1) (small : h*((n:ℝ)+1) ≤ 1/128)
    (ht : 0 < τ) (hg : 512*((n:ℝ)+1)^2 ≤ G)
    (hz : ∀ i, ‖z i‖ ≤ 2) (hw : ∀ i, ‖w i‖ ≤ 2)
    (close : ∀ i, ‖z i - w i‖ ≤ 2*h)
    (bright : G*τ*h^2 < ctrl a y z u h τ) :
    G*τ*h^2/2 ≤ ctrl a y w v h τ := by
  have h1 : (∑ i, mids (v i) * ‖y i‖^2) ≤ 2 := by
    have hp := sum_le_sum (s := univ) (fun i _ =>
      mul_le_mul_of_nonneg_right (mids_bounds (v i)).2 (sq_nonneg ‖y i‖))
    rw [← mul_sum] at hp
    nlinarith [sq_nonneg ‖a‖]
  have h2 := (norm_bounds u hs hz).1
  have h3 := (norm_bounds v hs hw).1
  unfold ctrl at *
  have h4 := (lt_div_iff₀ (show 0 < denom z u h by linarith)).mp bright
  rw [show G*τ*h^2*denom z u h = τ*(G*h^2*denom z u h) by ring] at h4
  have h5 := (mul_lt_mul_iff_right₀ ht).mp h4
  have h6 := bright_scalar h5 (sum_nonneg fun i _ =>
    mul_nonneg (mids_bounds (u i)).1 (sq_nonneg _)) h1 h2
    (close_denoms u v hh hs small hz hw close) (by simp) hg
    (close_affine hy close) (norm_nonneg _) hh
  rw [le_div_iff₀ (show 0 < denom w v h by linarith),
    show G*τ*h^2/2*denom w v h = τ*(G*h^2/2*denom w v h) by ring]
  exact mul_le_mul_of_nonneg_left h6 ht.le

theorem legal_increment (a : ℂ) (y origin : Fin (n+1) → ℂ)
    (hy : ‖a‖^2 + ∑ i, ‖y i‖^2 = 1)
    {h τ G : ℝ} (hh : 0 < h) (hs : h^2*((n:ℝ)+1) ≤ 1) (ht : 0 < τ)
    (hg : 512*((n:ℝ)+1)^2 ≤ G) (small : h*((n:ℝ)+1) ≤ 1/128)
    (hb : box origin h N)
    (W : Label n N → Control n → ℝ) (hw : ∀ l u, 0 ≤ W l u)
    (hw1 : ∀ l, ∑ u, W l u = 1) (i : Label n N) :
    increment a y origin h τ G W i ∈ Set.Icc 0 (τ / (2*(n+2:ℝ))) := by
  have hp : 0 < G := lt_of_lt_of_le (by positivity) hg
  have hbri : (∃ u, 4*(G*τ*(h/2)^2) < parent a y origin h τ i.1 u) →
      ∀ v, 2*(G*τ*(h/2)^2) ≤ parent a y origin h τ i.1 v := by
    rintro ⟨u,hu⟩ v
    rw [show 4*(G*τ*(h/2)^2) = G*τ*h^2 by ring] at hu
    rw [show 2*(G*τ*(h/2)^2) = G*τ*h^2/2 by ring]
    exact bright_ctrl u v hy hh hs small ht hg (greville_norm hh hb u i.1)
      (greville_norm hh hb v i.1) (close_nodes hh u v i.1) hu
  have hm := guard_increment _ _ (hw i) (hw1 i) _ (by positivity) hbri
  have den : 0 < 6 * G * (n+2:ℝ) * (h/2)^2 := by positivity
  refine ⟨div_nonneg hm.1 den.le, ?_⟩
  unfold increment
  dsimp only
  rw [div_le_iff₀ den]
  exact hm.2.trans (le_of_eq (by field_simp; ring))

set_option synthInstance.maxSize 2048 in
/-- No range or sparsity hypothesis on the output probabilities. Both
are derived from the rank-one coefficients and the stochastic row. -/
theorem chart_exact (a : ℂ) (y origin : Fin (n+1) → ℂ)
    (hy : ‖a‖^2 + ∑ i, ‖y i‖^2 = 1)
    {h τ G : ℝ} (hh : 0 < h) (hs : h^2*((n:ℝ)+1) ≤ 1) (ht : 0 < τ)
    (hg : 512*((n:ℝ)+1)^2 ≤ G) (small : h*((n:ℝ)+1) ≤ 1/128)
    (tube : width n G*h ≤ 1/2) (hb : box origin h N)
    (W : Label n N → Control n → ℝ) (hw : ∀ l u, 0 ≤ W l u)
    (hw1 : ∀ l, ∑ u, W l u = 1) (i : Label n N) :
    (∫ u in Set.Icc (0:ℝ) 1, ∑ F : Label n N → Fin (buckets n G N),
      Compress.weight F * (2*(τ / (2*(n+2:ℝ))) * Compress.accept F
        (Compress.dark (increment a y origin h τ G W) (τ / (2*(n+2:ℝ))) u) (F i))) =
      increment a y origin h τ G W i :=
  bucket_exact a y origin hy hh hs ht (lt_of_lt_of_le (by positivity) hg)
    tube hb W hw hw1 i (legal_increment a y origin hy hh hs ht hg small hb W hw hw1 i)
end PaperOne.Charts
end
end

section
-- Tensor
open Finset
noncomputable section
namespace PaperOne.Tensor
open Charts

def B (t : ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then (1-t)^2 else if j = 1 then 2*t*(1-t) else t^2

def row (c : Fin 2) (i j : Fin 3) : ℝ :=
  if c = 0 then
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 2 then 0 else 1/2)
    else (if j = 1 then 1/2 else 1/4)
  else
    if i = 0 then (if j = 1 then 1/2 else 1/4)
    else if i = 1 then (if j = 0 then 0 else 1/2)
    else (if j = 2 then 1 else 0)

def up (c : Fin 2) (t : ℝ) := ((c.val:ℝ)+t)/2

theorem B_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (j : Fin 3) : 0 ≤ B t j := by
  unfold B
  split_ifs
  · exact sq_nonneg _
  · exact mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2)
  · exact sq_nonneg _

theorem B_sum (t : ℝ) : ∑ j, B t j = 1 := by
  rw [Fin.sum_univ_three]
  norm_num [B]
  ring

theorem row_pos (c : Fin 2) (i j : Fin 3) : 0 ≤ row c i j := by
  unfold row
  split_ifs <;> norm_num

theorem row_sum (c : Fin 2) (i : Fin 3) : ∑ j, row c i j = 1 := by
  rw [Fin.sum_univ_three]
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [row]

theorem axis (c : Fin 2) (t : ℝ) (j : Fin 3) :
    B (up c t) j = ∑ i, B t i * row c i j := by
  rw [Fin.sum_univ_three]
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [B, up, row] <;> ring

theorem pair_sum (u v : Fin 3 → ℝ) :
    ∑ p : Point 3, u p.1 * v p.2 = (∑ i, u i) * ∑ j, v j := by
  rw [Fintype.sum_prod_type, sum_mul]
  simp only [mul_sum]

def pairB (t : ℝ × ℝ) (i : Point 3) := B t.1 i.1 * B t.2 i.2
def pairRow (c : Point 2) (i j : Point 3) := row c.1 i.1 j.1 * row c.2 i.2 j.2
def pairUp (c : Point 2) (t : ℝ × ℝ) := (up c.1 t.1, up c.2 t.2)

theorem pair_axis (c : Point 2) (t : ℝ × ℝ) (j : Point 3) :
    pairB (pairUp c t) j = ∑ i, pairB t i * pairRow c i j := by
  unfold pairB pairUp pairRow
  dsimp only
  rw [axis, axis, ← pair_sum (fun i => B t.1 i * row c.1 i j.1)
    (fun i => B t.2 i * row c.2 i j.2)]
  apply sum_congr rfl
  intro i _
  ring

variable {n N : ℕ}
abbrev Coord (n : ℕ) := Fin (n+1) → ℝ × ℝ
abbrev Child (n : ℕ) := Grid n 2

def basis (t : Coord n) (j : Control n) := ∏ k, pairB (t k) (j k)
def splitRow (c : Child n) (i j : Control n) := ∏ k, pairRow (c k) (i k) (j k)
def parentCoord (c : Child n) (t : Coord n) : Coord n := fun k => pairUp (c k) (t k)

theorem basis_pos (t : Coord n) (ht : ∀ k, (t k).1 ∈ Set.Icc (0:ℝ) 1 ∧
    (t k).2 ∈ Set.Icc (0:ℝ) 1) (i : Control n) : 0 ≤ basis t i :=
  prod_nonneg fun k _ => mul_nonneg (B_nonneg (ht k).1 _) (B_nonneg (ht k).2 _)

theorem basis_total (t : Coord n) : ∑ j, basis t j = 1 := by
  unfold basis
  rw [← Fintype.prod_sum (fun k => pairB (t k))]
  apply prod_eq_one
  intro k _
  unfold pairB
  rw [pair_sum, B_sum, B_sum, one_mul]

theorem split_pos (c : Child n) (i j : Control n) : 0 ≤ splitRow c i j :=
  prod_nonneg fun _ _ => mul_nonneg (row_pos _ _ _) (row_pos _ _ _)

theorem split_total (c : Child n) (i : Control n) : ∑ j, splitRow c i j = 1 := by
  unfold splitRow
  rw [← Fintype.prod_sum (fun k => pairRow (c k) (i k))]
  apply prod_eq_one
  intro k _
  unfold pairRow
  rw [pair_sum, row_sum, row_sum, one_mul]

theorem compatibility (c : Child n) (t : Coord n) (j : Control n) :
    basis (parentCoord c t) j = ∑ i, basis t i * splitRow c i j := by
  unfold basis parentCoord splitRow
  simp_rw [pair_axis]
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

def mass (w d : Control n → ℝ) := ∑ i, w i * d i
def law (w d : Control n → ℝ) (j : Control n) := w j * d j / mass w d

theorem mass_pos {w d : Control n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∑ i, w i = 1) (hd : ∀ i, 0 < d i) : 0 < mass w d := by
  have ex : ∃ i, 0 < w i := by
    by_contra! hn
    have e : ∀ i, w i = 0 := fun i => le_antisymm (hn i) (hw i)
    simp [e] at h
  obtain ⟨i,hi⟩ := ex
  exact lt_of_lt_of_le (mul_pos hi (hd i)) (single_le_sum
    (fun j _ => mul_nonneg (hw j) (hd j).le) (mem_univ i))

theorem law_probability {w d : Control n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∑ i, w i = 1) (hd : ∀ i, 0 < d i) :
    (∀ i, 0 ≤ law w d i) ∧ ∑ i, law w d i = 1 := by
  have hp := mass_pos hw h hd
  refine ⟨fun i => div_nonneg (mul_nonneg (hw i) (hd i).le) hp.le, ?_⟩
  unfold law
  rw [← sum_div]
  exact div_self hp.ne'

def refineCoeff (c : Child n) (d : Control n → ℝ) (i : Control n) :=
  mass (splitRow c i) d

def W (c : Child n) (d : Control n → ℝ) (i : Control n) :=
  law (splitRow c i) d

theorem refined_pos (c : Child n) {d : Control n → ℝ} (hd : ∀ i, 0 < d i)
    (i : Control n) : 0 < refineCoeff c d i :=
  mass_pos (split_pos c i) (split_total c i) hd

theorem stochastic (c : Child n) {d : Control n → ℝ} (hd : ∀ i, 0 < d i)
    (i : Control n) : (∀ j, 0 ≤ W c d i j) ∧ ∑ j, W c d i j = 1 :=
  law_probability (split_pos c i) (split_total c i) hd

theorem normalized_coeff (c : Child n) {d : Control n → ℝ} (hd : ∀ i, 0 < d i)
    (p : Control n → ℝ) (i : Control n) :
    (∑ j, W c d i j * (p j / d j)) = refineCoeff c p i / refineCoeff c d i :=
  (normalize_row (splitRow c i) d p _ hd (split_pos c i) rfl (refined_pos c hd i)).2.2

theorem mass_eq (c : Child n) (t : Coord n) (d : Control n → ℝ) :
    mass (basis t) (refineCoeff c d) = mass (basis (parentCoord c t)) d :=
  transport _ _ _ (compatibility c t) d

theorem normalized (c : Child n) (t : Coord n) {d : Control n → ℝ}
    (hd : ∀ i, 0 < d i) (j : Control n) :
    law (basis (parentCoord c t)) d j =
    ∑ i, law (basis t) (refineCoeff c d) i * W c d i j := by
  unfold W law
  rw [mass_eq]
  exact normalized_compatibility _ _ _ _ _ _ (refined_pos c hd) (compatibility c t) j

def chartDenom (o : Fin (n+1) → ℂ) (h : ℝ) (b : Grid n N) (j : Control n) :=
  denom (node h (greville o h j) b) j h

def chartRow (o : Fin (n+1) → ℂ) (h : ℝ) (l : Label n N) :=
  W l.2.1 (chartDenom o h l.1) l.2.2

theorem chart_positive {o : Fin (n+1) → ℂ} {h : ℝ} (hh : 0 < h)
    (hs : h^2*((n:ℝ)+1) ≤ 1) (hb : box o h N) (b : Grid n N) (j : Control n) :
    0 < chartDenom o h b j :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (norm_bounds j hs (greville_norm hh hb j b)).1

theorem chart_stochastic {o : Fin (n+1) → ℂ} {h : ℝ} (hh : 0 < h)
    (hs : h^2*((n:ℝ)+1) ≤ 1) (hb : box o h N) (l : Label n N) :
    (∀ j, 0 ≤ chartRow o h l j) ∧ ∑ j, chartRow o h l j = 1 :=
  stochastic l.2.1 (chart_positive hh hs hb l.1) l.2.2

set_option synthInstance.maxSize 2048 in
theorem tensor_exact (a : ℂ) (y origin : Fin (n+1) → ℂ)
    (hy : ‖a‖^2 + ∑ i, ‖y i‖^2 = 1)
    {h τ G : ℝ} (hh : 0 < h) (hs : h^2*((n:ℝ)+1) ≤ 1) (ht : 0 < τ)
    (hg : 512*((n:ℝ)+1)^2 ≤ G) (small : h*((n:ℝ)+1) ≤ 1/128)
    (tube : width n G*h ≤ 1/2) (hb : box origin h N) (i : Label n N) :
    (∫ u in Set.Icc (0:ℝ) 1, ∑ F : Label n N → Fin (buckets n G N),
      Compress.weight F * (2*(τ / (2*(n+2:ℝ))) * Compress.accept F
        (Compress.dark (increment a y origin h τ G (chartRow origin h)) (τ / (2*(n+2:ℝ))) u)
          (F i))) = increment a y origin h τ G (chartRow origin h) i :=
  chart_exact a y origin hy hh hs ht hg small tube hb (chartRow origin h)
    (fun l => (chart_stochastic hh hs hb l).1) (fun l => (chart_stochastic hh hs hb l).2) i

/-- Extract a single complex-coordinate marginal from a tensor product. -/
theorem marginal (p : Fin (n+1) → Point 3 → ℝ)
    (hp : ∀ i, ∑ j, p i j = 1) (i : Fin (n+1)) (f : Point 3 → ℝ) :
    (∑ u : Control n, (∏ k, p k (u k)) * f (u i)) = ∑ j, p i j * f j := by
  let g := fun (k : Fin (n+1)) (j : Point 3) => p k j * (if k = i then f j else 1)
  calc
    _ = ∑ u : Control n, ∏ k, g k (u k) := by
      apply sum_congr rfl
      intro u _
      unfold g
      rw [prod_mul_distrib]
      simp
    _ = ∏ k, ∑ j, g k j := (Fintype.prod_sum g).symm
    _ = _ := by
      rw [prod_eq_single i]
      · simp [g]
      · intro k _ hk
        simp [g,hk,hp]
      · simp

def axisVal (x h : ℝ) (j : Fin 3) := x + (h/2)*j.val
def mid (j : Fin 3) : ℝ := if j.val = 1 then 1 else 0
def axisSq (x h : ℝ) (j : Fin 3) := axisVal x h j ^ 2 - h^2/4 * mid j

theorem axis_eval (x h t : ℝ) :
    ∑ j, B t j * axisSq x h j = (x+h*t)^2 := by
  rw [Fin.sum_univ_three]
  norm_num [B, axisSq, axisVal, mid]
  ring

theorem axis_child (x h : ℝ) (c : Fin 2) (i : Fin 3) :
    ∑ j, row c i j * axisSq x h j = axisSq (x + h/2*c.val) (h/2) i := by
  rw [Fin.sum_univ_three]
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [row, axisSq, axisVal, mid] <;> ring

def sqPair (x : ℂ) (h : ℝ) (j : Point 3) :=
  axisSq x.re h j.1 + axisSq x.im h j.2

theorem pair_marginal (u v : Fin 3 → ℝ) (hu : ∑ j, u j = 1) (hv : ∑ j, v j = 1)
    (x : ℂ) (h : ℝ) :
    ∑ j : Point 3, (u j.1 * v j.2) * sqPair x h j =
      (∑ j, u j * axisSq x.re h j) + (∑ j, v j * axisSq x.im h j) := by
  calc
    _ = (∑ j : Point 3, (u j.1 * axisSq x.re h j.1) * v j.2) +
        (∑ j : Point 3, u j.1 * (v j.2 * axisSq x.im h j.2)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      unfold sqPair
      ring
    _ = _ := by
      rw [pair_sum (fun j => u j * axisSq x.re h j) v,
        pair_sum u (fun j => v j * axisSq x.im h j), hu, hv, one_mul, mul_one]

def coeffD (x : Fin (n+1) → ℂ) (h : ℝ) (u : Control n) :=
  1 + ∑ k, sqPair (x k) h (u k)

theorem coeff_chart (o : Fin (n+1) → ℂ) (h : ℝ) (b : Grid n N) (j : Control n) :
    chartDenom o h b j = coeffD (node h o b) h j := by
  unfold chartDenom denom coeffD
  rw [mul_sum, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [node,greville,lattice,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, sqPair, axisSq, axisVal,
    mid, mids]
  ring

theorem tensor_mass (p : Fin (n+1) → Point 3 → ℝ)
    (hp : ∀ i, ∑ j, p i j = 1) (x : Fin (n+1) → ℂ) (h : ℝ) :
    mass (fun u => ∏ k, p k (u k)) (coeffD x h) =
      1 + ∑ k, ∑ j, p k j * sqPair (x k) h j := by
  unfold mass coeffD
  simp only [mul_add, mul_one, mul_sum, sum_add_distrib]
  rw [← Fintype.prod_sum p, sum_comm]
  simp_rw [hp,marginal p hp]
  simp

def childBase (x : Fin (n+1) → ℂ) (h : ℝ) (c : Child n) :=
  fun k => x k + ((h/2:ℝ):ℂ) * lattice (c k)

theorem denom_child (x : Fin (n+1) → ℂ) (h : ℝ) (c : Child n) (i : Control n) :
    refineCoeff c (coeffD x h) i = coeffD (childBase x h c) (h/2) i := by
  unfold refineCoeff splitRow
  have hp (k) : ∑ j, pairRow (c k) (i k) j = 1 := by
    unfold pairRow
    rw [pair_sum,row_sum,row_sum,one_mul]
  rw [tensor_mass (fun k => pairRow (c k) (i k)) hp]
  unfold coeffD
  congr 1
  apply sum_congr rfl
  intro k _
  unfold pairRow
  rw [pair_marginal _ _ (row_sum _ _) (row_sum _ _), axis_child, axis_child]
  simp [sqPair,childBase,lattice]

theorem denom_eval (x : Fin (n+1) → ℂ) (h : ℝ) (t : Coord n) :
    mass (basis t) (coeffD x h) =
      1 + ∑ k, (((x k).re + h*(t k).1)^2 + ((x k).im + h*(t k).2)^2) := by
  unfold basis
  have hp (k) : ∑ j, pairB (t k) j = 1 := by
    unfold pairB
    rw [pair_sum,B_sum,B_sum,one_mul]
  rw [tensor_mass (fun k => pairB (t k)) hp]
  congr 1
  apply sum_congr rfl
  intro k _
  unfold pairB
  rw [pair_marginal _ _ (B_sum _) (B_sum _), axis_eval, axis_eval]

theorem chart_compatibility {o : Fin (n+1) → ℂ} {h : ℝ} (hh : 0 < h)
    (hs : h^2*((n:ℝ)+1) ≤ 1) (hb : box o h N) (b : Grid n N)
    (c : Child n) (t : Coord n) (j : Control n) :
    law (basis (parentCoord c t)) (chartDenom o h b) j =
      ∑ i, law (basis t) (coeffD (childBase (node h o b) h c) (h/2)) i *
        chartRow o h (b,c,i) j := by
  have e : refineCoeff c (chartDenom o h b) = coeffD (childBase (node h o b) h c) (h/2) := by
    rw [show chartDenom o h b = coeffD (node h o b) h from funext (coeff_chart o h b)]
    exact funext (denom_child _ _ _)
  rw [← e]
  exact normalized c t (chart_positive hh hs hb b) j
end PaperOne.Tensor
end
end

section
-- POVM
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace PaperOne.POVM

abbrev Mat (d : ℕ) := Fin d → Fin d → ℂ
variable {d : ℕ}

def gram (v : Fin d → Vec d) : Mat d := fun i j => ⟪v i,v j⟫_ℂ
def positive (m : Mat d) := ∃ v, m = gram v
def mass (m : Mat d) := ∑ i, (m i i).re

def pivot (k : Fin d) (m : Mat d) (i : Fin d) : ℂ :=
  m i k / (Real.sqrt (m k k).re : ℂ)

def step (k : Fin d) (m : Mat d) : Mat d :=
  fun i j => m i j - pivot k m i * conj (pivot k m j)

theorem pivot_meas (k i : Fin d) : Measurable (fun m : Mat d => pivot k m i) := by
  unfold pivot
  fun_prop

theorem step_meas (k : Fin d) : Measurable (step k) := by
  unfold step pivot
  fun_prop

def unit (x : Vec d) := (‖x‖ : ℂ)⁻¹ • x

theorem unit_norm {x : Vec d} (h : x ≠ 0) : ‖unit x‖ = 1 := by
  rw [unit, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem pivot_gram (v : Fin d → Vec d) (k i : Fin d) :
    pivot k (gram v) i = ⟪v i,unit (v k)⟫_ℂ := by
  unfold pivot gram unit
  rw [inner_smul_right, div_eq_inv_mul]
  have h : (⟪v k,v k⟫_ℂ).re = ‖v k‖ ^ 2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (v k)).symm
  rw [h, Real.sqrt_sq (norm_nonneg _)]

theorem step_pos (k : Fin d) {m : Mat d} (h : positive m) : positive (step k m) := by
  obtain ⟨v,rfl⟩ := h
  by_cases hz : v k = 0
  · refine ⟨v,?_⟩
    funext i j
    simp [step, pivot_gram, hz, unit]
  let u := unit (v k)
  have huu : ⟪u,u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, show ‖u‖ = 1 from unit_norm hz, RCLike.ofReal_one, one_pow]
  refine ⟨fun i => v i - ⟪u,v i⟫_ℂ • u,?_⟩
  funext i j
  rw [step, pivot_gram, pivot_gram]
  unfold gram
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_left,
    inner_smul_left, inner_smul_right, huu, inner_conj_symm, inner_conj_symm]
  dsimp [u]
  ring

theorem step_zero (k : Fin d) {m : Mat d} (h : positive m) (j : Fin d) :
    step k m k j = 0 := by
  obtain ⟨v,rfl⟩ := h
  rw [step, pivot_gram, pivot_gram, inner_conj_symm]
  by_cases hz : v k = 0
  · simp [gram, hz]
  have hn : (‖v k‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  unfold gram unit
  rw [inner_smul_right, inner_smul_left, map_inv₀, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K]
  change ⟪v k,v j⟫_ℂ - (‖v k‖ : ℂ)⁻¹ * (‖v k‖ : ℂ)^2 *
    ((‖v k‖ : ℂ)⁻¹ * ⟪v k,v j⟫_ℂ) = 0
  field_simp
  ring

def residual (m : Mat d) : ℕ → Mat d
  | 0 => m
  | n+1 => if h : n < d then step ⟨n,h⟩ (residual m n) else residual m n

theorem residual_meas (n : ℕ) : Measurable (fun m : Mat d => residual m n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    by_cases h : n < d
    · simpa only [Function.comp_def, residual, h, ↓reduceDIte] using (step_meas ⟨n,h⟩).comp ih
    · simpa only [residual, h, ↓reduceDIte] using ih

theorem residual_pos {m : Mat d} (h : positive m) (n : ℕ) : positive (residual m n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [residual]
    split
    · exact step_pos _ ih
    · exact ih

theorem exhausted {m : Mat d} (h : positive m) (n : ℕ) (i j : Fin d) (hi : i.val < n) :
    residual m n i j = 0 := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [residual]
    split
    next hn =>
      by_cases he : i.val = n
      · have hi' : i = ⟨n,hn⟩ := Fin.ext he
        rw [hi']
        exact step_zero _ (residual_pos h n) j
      · have hlt : i.val < n := by omega
        simp [step, pivot, ih _ hlt]
    next hn => exact ih j (by omega)

def col (m : Mat d) (k : Fin d) : Vec d := WithLp.toLp 2 (pivot k (residual m k.val))

theorem col_meas (k : Fin d) : Measurable (fun m : Mat d => col m k) := by
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).measurable.comp
    ((Measurable.of_eval (pivot_meas k)).comp (residual_meas k.val))

theorem reconstruct {m : Mat d} (h : positive m) (i j : Fin d) :
    (∑ k, col m k i * conj (col m k j)) = m i j := by
  have he (k : Fin d) : col m k i * conj (col m k j) =
      residual m k.val i j - residual m (k.val+1) i j := by
    simp [col, residual, step, k.isLt]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun k => residual m k i j - residual m (k+1) i j),
    sum_range_sub', exhausted h d i j i.isLt, sub_zero]
  rfl

theorem col_mass {m : Mat d} (h : positive m) :
    (∑ k, ‖col m k‖^2) = mass m := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [sum_comm]
  unfold mass
  apply sum_congr rfl
  intro i _
  rw [← reconstruct h i i, Complex.re_sum]
  simp only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

def traceProduct (m e : Mat d) := (∑ i, ∑ j, m i j * e j i).re

def rank (v : Vec d) : Mat d := fun i j => v i * conj (v j)

theorem rank_trace (v w : Vec d) :
    (∑ i, ∑ j, rank v i j * rank w j i) = (↑(‖⟪v,w⟫_ℂ‖ ^ 2) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, inner_conj_symm]
  simp only [rank, PiLp.inner_apply, RCLike.inner_apply]
  rw [mul_comm, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem born_refinement {m e : Mat d} (hm : positive m) (he : positive e) :
    traceProduct m e = ∑ k, ∑ l, ‖⟪col m k,col e l⟫_ℂ‖ ^ 2 := by
  unfold traceProduct
  have hs : ∀ i j, m i j * e j i =
      ∑ k, ∑ l, rank (col m k) i j * rank (col e l) j i := by
    intro i j
    rw [← reconstruct hm i j, ← reconstruct he j i, sum_mul]
    simp_rw [mul_sum]
    rfl
  simp_rw [hs]
  conv_lhs =>
    arg 1
    enter [2,i]
    rw [sum_comm]
    enter [2,k]
    rw [sum_comm]
  rw [sum_comm]
  conv_lhs =>
    arg 1
    enter [2,k]
    rw [sum_comm]
  simp only [rank_trace, Complex.re_sum, Complex.ofReal_re]

def ray (z : Pure d) (v : Vec d) : Pure d := if h : v = 0 then z else ⟨unit v, unit_norm h⟩

theorem ray_meas (z : Pure d) : Measurable (ray z) := by
  have eq : (fun v => (ray z v).val) = fun v => if v = 0 then z.val else unit v := by
    funext v
    by_cases h : v = 0 <;> simp [ray,h]
  have h : Measurable (fun v => (ray z v).val) := by
    rw [eq]
    apply Measurable.ite (measurableSet_singleton (0 : Vec d)) measurable_const
    unfold unit
    fun_prop
  exact h.subtype_mk

theorem ray_expand (z : Pure d) (v : Vec d) : (‖v‖ : ℂ) • (ray z v).val = v := by
  by_cases h : v = 0
  · simp [h]
  have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  simp [ray,h,unit, smul_smul,hn]

theorem ray_born (z : Pure d) (v w : Vec d) :
    ‖⟪v,w⟫_ℂ‖^2 = ‖v‖^2 * (‖w‖^2 * born (ray z v) (ray z w)) := by
  have h := congrArg (fun x : Vec d => ⟪x,w⟫_ℂ) (ray_expand z v)
  rw [← h, inner_smul_left]
  have h' := congrArg (fun y : Vec d => ⟪(ray z v).val,y⟫_ℂ) (ray_expand z w)
  rw [← h', inner_smul_right, Complex.conj_ofReal, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs]
  rfl

def weight (m : Mat d) (k : Fin d) := ‖col m k‖^2
def state (z : Pure d) (m : Mat d) (k : Fin d) := ray z (col m k)

theorem measurable_data (z : Pure d) (k : Fin d) :
    Measurable (fun m : Mat d => weight m k) ∧ Measurable (fun m : Mat d => state z m k) :=
  ⟨(col_meas k).norm.pow_const 2, (ray_meas z).comp (col_meas k)⟩

theorem scaled_rank (z : Pure d) (v : Vec d) (i j : Fin d) :
    (↑(‖v‖ ^ 2) : ℂ) * rank (ray z v).val i j = rank v i j := by
  conv_rhs => rw [← ray_expand z v]
  simp only [rank, PiLp.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
    Complex.ofReal_pow]
  ring

theorem reconstruct_rays {m : Mat d} (h : positive m) (z : Pure d) (i j : Fin d) :
    (∑ k, (weight m k : ℂ) * rank (state z m k).val i j) = m i j := by
  simp only [weight, state, scaled_rank]
  exact reconstruct h i j

theorem mixed_born {m e : Mat d} (hm : positive m) (he : positive e) (z : Pure d) :
    traceProduct m e = ∑ k, weight m k * ∑ l, weight e l *
      born (state z m k) (state z e l) := by
  rw [born_refinement hm he]
  simp only [weight, state, mul_sum, ← ray_born]

variable {A : Type*} [Fintype A]

def complete (E : A → Mat d) := ∀ i j, ∑ a, E a i j = if i = j then 1 else 0

theorem effects_refined {E : A → Mat d} (hE : ∀ a, positive (E a)) (hc : complete E)
    (z : Pure d) (i j : Fin d) :
    (∑ a, ∑ l, (weight (E a) l : ℂ) * rank (state z (E a) l).val i j) =
      if i = j then 1 else 0 := by
  simp_rw [fun a => reconstruct_rays (hE a) z i j]
  exact hc i j

theorem effects_mass {E : A → Mat d} (hE : ∀ a, positive (E a)) (hc : complete E) :
    (∑ a, ∑ l, weight (E a) l) = d := by
  simp only [weight, fun a => col_mass (hE a), mass]
  rw [sum_comm]
  unfold complete at hc
  simp_rw [← Complex.re_sum, hc]
  simp

theorem total_law {E : A → Mat d} (hc : complete E) {m : Mat d} (ht : mass m = 1) :
    ∑ a, traceProduct m (E a) = 1 := by
  unfold traceProduct
  rw [← Complex.re_sum, sum_comm]
  conv_lhs =>
    arg 1
    enter [2,i]
    rw [sum_comm]
  unfold complete at hc
  simp_rw [← mul_sum,hc]
  simpa [mass, Complex.re_sum] using ht

theorem weight_nonneg (m : Mat d) (k : Fin d) : 0 ≤ weight m k := sq_nonneg _

theorem weight_sum {m : Mat d} (h : positive m) (ht : mass m = 1) :
    ∑ k, weight m k = 1 := (col_mass h).trans ht

theorem effect_law {E : A → Mat d} (hE : ∀ a, positive (E a)) (hc : complete E)
    (z x : Pure d) :
    ∑ a, ∑ l, weight (E a) l * born x (state z (E a) l) = 1 := by
  have h : mass (rank x.val) = 1 := by
    simp only [mass, rank, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, ← EuclideanSpace.norm_sq_eq, x.property, one_pow]
  rw [← total_law hc h]
  apply sum_congr rfl
  intro a _
  have h1 : ∀ i j, rank x.val i j * E a j i =
      ∑ l, rank x.val i j * rank (col (E a) l) j i := by
    intro i j
    rw [← reconstruct (hE a) j i, mul_sum]
    rfl
  unfold traceProduct
  simp_rw [h1]
  conv_rhs =>
    arg 1
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  simp only [rank_trace, Complex.re_sum, Complex.ofReal_re]
  apply sum_congr rfl
  intro l _
  have eq := ray_born z x.val (col (E a) l)
  have ex : ray z x.val = x := by
    apply Subtype.ext
    simpa [x.property] using ray_expand z x.val
  rw [ex, x.property, one_pow, one_mul] at eq
  exact eq.symm

/-! Coarse common reserve. This avoids all measurable support-reduction pivots,
including a cap on the number of POVM outcomes. -/

variable {I : Type*} [Fintype I] [Nonempty I]

def common (U : I → A → ℝ) (a : A) := univ.inf' univ_nonempty (fun i => U i a)
def fallback (U : I → A → ℝ) (a : A) := common U a / ∑ b, common U b
def adjust (R u : A → ℝ) (w : ℝ) (a : A) := u a - ((∑ b, u b)-w)*R a

omit [Fintype A] in
theorem common_cont (a : A) : Continuous (fun U : I → A → ℝ => common U a) := by
  apply Continuous.finset_inf'_apply (f := fun i (U : I → A → ℝ) => U i a)
  intro i _
  fun_prop

theorem fallback_meas : Measurable (fallback (I := I) (A := A)) := by
  apply Measurable.of_eval
  intro a
  exact (common_cont a).measurable.div
    (Finset.measurable_sum univ (fun i _ => (common_cont i).measurable))

theorem adjust_meas : Measurable (fun t : (A → ℝ) × (A → ℝ) × ℝ =>
    adjust t.1 t.2.1 t.2.2) := by
  unfold adjust
  fun_prop

theorem common_lower (U : I → A → ℝ) (p ε : A → ℝ)
    (hp : ∑ a, p a = 1) (he : ∑ a, ε a ≤ 1/4)
    (ha : ∀ i a, |U i a - p a| ≤ ε a) :
    3/4 ≤ ∑ a, common U a := by
  calc
    _ ≤ ∑ a, (p a - ε a) := by rw [sum_sub_distrib, hp]; linarith
    _ ≤ _ := by
      apply sum_le_sum
      intro a _
      apply Finset.le_inf'
      intro i _
      linarith [(abs_le.mp (ha i a)).1]

theorem adjust_sum (R u : A → ℝ) (w : ℝ) (hR : ∑ b, R b = 1) :
    ∑ a, adjust R u w a = w := by
  unfold adjust
  rw [sum_sub_distrib, ← mul_sum, hR, mul_one]
  ring

theorem coarse_fallback (U : I → A → ℝ) (p ε : A → ℝ) (w : ℝ)
    (hp : ∑ a, p a = 1) (he : ∑ a, ε a ≤ 1/4)
    (ha : ∀ i a, |U i a - p a| ≤ ε a)
    (hu : ∀ i a, 0 ≤ U i a) (hw : 1/2 ≤ w) :
    (∀ a, 0 ≤ fallback U a) ∧ (∑ a, fallback U a) = 1 ∧
    (∀ i a, 0 ≤ adjust (fallback U) (U i) w a) ∧
    (∀ i, ∑ a, adjust (fallback U) (U i) w a = w) := by
  have hmin := common_lower U p ε hp he ha
  have hpos : 0 < ∑ a, common U a := by linarith
  have hbase (a : A) : 0 ≤ common U a := Finset.le_inf' _ _ fun i _ => hu i a
  have hnon (a : A) : 0 ≤ fallback U a := div_nonneg (hbase a) hpos.le
  have hnorm : ∑ a, fallback U a = 1 := by
    unfold fallback
    rw [← sum_div, div_self hpos.ne']
  refine ⟨hnon, hnorm, ?_, fun i => adjust_sum _ _ _ hnorm⟩
  intro i a
  have hupper : ∑ b, U i b ≤ 1 + ∑ b, ε b := by
    rw [← hp, ← sum_add_distrib]
    apply sum_le_sum
    intro b _
    linarith [(abs_le.mp (ha i b)).2]
  apply sub_nonneg.mpr
  calc
    _ ≤ (∑ b, common U b) * fallback U a :=
      mul_le_mul_of_nonneg_right (by linarith) (hnon a)
    _ = common U a := by unfold fallback; field_simp
    _ ≤ U i a := Finset.inf'_le _ (mem_univ i)


omit [Nonempty I] in
theorem adjust_increment (R : A → ℝ) (u : I → A → ℝ) (v : A → ℝ) (W : I → ℝ)
    (w w' : ℝ) (q : A → ℝ) (hW : ∑ i, W i = 1)
    (h : ∀ a, (w'-w)*q a = v a - ∑ i, W i * u i a) (a : A) :
    adjust R v w' a - (∑ i, W i * adjust R (u i) w a) =
      (w'-w)*adjust R q 1 a := by
  have hm : (w'-w)*(∑ b, q b) = (∑ b, v b) - ∑ i, W i * ∑ b, u i b := by
    rw [mul_sum]
    simp_rw [h, sum_sub_distrib]
    rw [sum_comm (s := (univ : Finset A)) (t := (univ : Finset I))]
    simp_rw [← mul_sum]
  unfold adjust
  simp only [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul, hW]
  linear_combination -(h a) + R a * hm

theorem adjust_distribution (R q : A → ℝ) (hr : ∀ b, 0 ≤ R b) (hs : ∑ b, R b = 1)
    (hq : ∀ b, 0 ≤ q b) (h : ∑ b, q b ≤ 1) :
    (∀ a, 0 ≤ adjust R q 1 a) ∧ (∑ a, adjust R q 1 a) = 1 := by
  refine ⟨fun a => sub_nonneg.mpr ?_, adjust_sum _ _ _ hs⟩
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hr a)).trans (hq a)

theorem born_lipschitz (x y z : Pure d) :
    |born x z - born y z| ≤ 2 * ‖x.val - y.val‖ := by
  have hl := abs_norm_sub_norm_le ⟪x.val,z.val⟫_ℂ ⟪y.val,z.val⟫_ℂ
  rw [← inner_sub_left] at hl
  have hn := hl.trans (norm_inner_le_norm _ _)
  rw [z.property, mul_one] at hn
  have le1 (w : Pure d) : ‖⟪w.val,z.val⟫_ℂ‖ ≤ 1 := by
    simpa [w.property,z.property] using norm_inner_le_norm (𝕜 := ℂ) w.val z.val
  unfold born
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith [le1 x,le1 y]) hn (abs_nonneg _) (by norm_num)

theorem node_error (x y z : Pure d) {t p g r : ℝ} (ht : 0 ≤ t)
    (hr : ‖x.val-y.val‖ ≤ r) (hg : 0 ≤ g)
    (he : |p - t*born x z| ≤ t*g) :
    |max (p - t*g) 0 - t*born y z| ≤ (2*r+2*g)*t := by
  have h1 := mul_le_mul_of_nonneg_left ((abs_le.mp (born_lipschitz x y z)).1) ht
  have h2 := mul_le_mul_of_nonneg_left ((abs_le.mp (born_lipschitz x y z)).2) ht
  have h3 := mul_le_mul_of_nonneg_left hr ht
  have hh : 0 ≤ t * born y z := mul_nonneg ht (sq_nonneg _)
  have hy : 0 ≤ r := (norm_nonneg _).trans hr
  have hh' : 0 ≤ (2*r+2*g)*t := by positivity
  rw [abs_le]
  constructor
  · linarith [le_max_left (p-t*g) 0, (abs_le.mp he).1]
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [(abs_le.mp he).2, mul_nonneg ht hg]) (by linarith)

def guarded (p : I → A → ℝ) (t : A → ℝ) (g : ℝ) (i : I) (a : A) :=
  max (p i a - t a * g) 0

theorem frame_fallback (p : I → A → ℝ) (t : A → ℝ) (z : A → Pure d)
    (x : I → Pure d) (y : Pure d) (g r w : ℝ)
    (ht : ∀ a, 0 ≤ t a) (htd : ∑ a, t a = d)
    (hty : (∑ a, t a * born y (z a)) = 1)
    (hr : ∀ i, ‖(x i).val - y.val‖ ≤ r)
    (hg : 0 ≤ g) (hsize : (2*r+2*g)*d ≤ 1/4) (hw : 1/2 ≤ w)
    (he : ∀ i a, |p i a - t a*born (x i) (z a)| ≤ t a*g) :
    let U := guarded p t g
    (∀ a, 0 ≤ fallback U a) ∧ (∑ a, fallback U a) = 1 ∧
    (∀ i a, 0 ≤ adjust (fallback U) (U i) w a) ∧
    (∀ i, ∑ a, adjust (fallback U) (U i) w a = w) := by
  intro U
  apply coarse_fallback U _ (fun a => (2*r+2*g)*t a) w hty _ _
    (fun i a => le_max_right _ _) hw
  · rw [← mul_sum, htd]
    exact hsize
  · intro i a
    exact node_error _ _ _ (ht a) (hr i) hg (he i a)

omit [Nonempty I] in
theorem decoded_increment {O J : Type} [Fintype O] [Fintype J] [DecidableEq J] {H : ℕ}
    (R : O → ℝ) (u : I → O → ℝ) (v : O → ℝ) (W : I → ℝ)
    (w w' : ℝ) (q : O → J → ℝ) (b : O → ℝ) (j : J)
    (hW : ∑ i, W i = 1)
    (h : ∀ a, (w'-w)*q a j = v a - ∑ i, W i * u i a)
    (hh : 1 ≤ H) (hq : ∀ o, q o j ∈ Set.Icc (0:ℝ) (b o))
    (hs : ∀ o, 3*(univ.filter (fun j => q o j ≠ b o)).card ≤ H) (a : O) :
    adjust R v w' a - (∑ i, W i * adjust R (u i) w a) =
      (w'-w)*∑ F : J → Fin H, Compress.weight F * Compress.output F (F j) q b R a := by
  rw [adjust_increment R u v W w w' (fun o => q o j) hW h a,
    Compress.output_exact j q b R hh hq hs a]
  unfold adjust Compress.fill
  ring

/-- Normalizing a chart vector with a first coordinate equal to one is
2-Lipschitz on the chart. -/
theorem normalized_dist {v w : Vec d} (hv : 1 ≤ ‖v‖) (hw : 1 ≤ ‖w‖) :
    ‖unit v - unit w‖ ≤ 2 * ‖v-w‖ := by
  have vp : 0 < ‖v‖ := by linarith
  have wp : 0 < ‖w‖ := by linarith
  have vv : (‖v‖ : ℂ) • unit v = v := by
    have h : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast vp.ne'
    rw [unit, smul_smul, mul_inv_cancel₀ h, one_smul]
  have ww : (‖w‖ : ℂ) • unit w = w := by
    have h : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast wp.ne'
    rw [unit, smul_smul, mul_inv_cancel₀ h, one_smul]
  have eq : (‖v‖ : ℂ) • (unit v - unit w) =
      (v-w) + ((‖w‖-‖v‖ : ℝ):ℂ) • unit w := by
    rw [smul_sub, vv, Complex.ofReal_sub, sub_smul, ww]
    abel
  have h := norm_add_le (v-w) (((‖w‖-‖v‖ : ℝ):ℂ) • unit w)
  rw [← eq, norm_smul, norm_smul, unit_norm (norm_pos_iff.mp wp),
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg vp.le, mul_one] at h
  have hl := abs_norm_sub_norm_le w v
  rw [norm_sub_rev] at hl
  linarith [le_mul_of_one_le_left (norm_nonneg (unit v-unit w)) hv]

variable {n : ℕ}

def raw (z : Fin (n+1) → ℂ) : Vec (n+2) := WithLp.toLp 2 (Fin.cons 1 z)

theorem raw_norm (z : Fin (n+1) → ℂ) :
    ‖raw z‖^2 = 1 + ∑ i, ‖z i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [raw]

theorem raw_large (z : Fin (n+1) → ℂ) : 1 ≤ ‖raw z‖ := by
  have h := sum_nonneg (s := univ) fun i _ => sq_nonneg ‖z i‖
  nlinarith [raw_norm z, norm_nonneg (raw z)]

def node (z : Fin (n+1) → ℂ) : Pure (n+2) :=
  ⟨unit (raw z),unit_norm (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (raw_large z)))⟩

def first (y : Pure (n+2)) := conj (y.val 0)
def rest (y : Pure (n+2)) (i : Fin (n+1)) := conj (y.val i.succ)

theorem frame_norm (y : Pure (n+2)) :
    ‖first y‖^2 + ∑ i, ‖rest y i‖^2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq y.val
  rw [y.property, one_pow, Fin.sum_univ_succ] at h
  simpa [first, rest] using h.symm

theorem raw_overlap (z : Fin (n+1) → ℂ) (y : Pure (n+2)) :
    ‖Charts.affine (first y) (rest y) z‖^2 = ‖raw z‖^2 * born (node z) y := by
  have h : Charts.affine (first y) (rest y) z = ⟪y.val, raw z⟫_ℂ := by
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp [first, rest, Charts.affine, raw, RCLike.inner_apply, mul_comm]
  have hn := lt_of_lt_of_le zero_lt_one (raw_large z)
  rw [h, norm_inner_symm]
  unfold born node unit
  simp only [inner_smul_left, map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn.le, mul_pow]
  field_simp

theorem ctrl_error (y : Pure (n+2)) (z : Fin (n+1) → ℂ) (u : Charts.Control n)
    {t h : ℝ} (ht : 0 ≤ t) (hh : h^2*((n:ℝ)+1) ≤ 1) (hz : ∀ i, ‖z i‖ ≤ 2) :
    |Charts.ctrl (first y) (rest y) z u h t - t*born (node z) y| ≤ t*(h^2*((n:ℝ)+1)) := by
  let B := born (node z) y
  let M := ∑ i, Charts.mids (u i)
  let R := ∑ i, Charts.mids (u i)*‖rest y i‖^2
  have hb : 0 ≤ B := sq_nonneg _
  have hbu : B ≤ 1 := by
    have hh' : ‖⟪(node z).val,y.val⟫_ℂ‖ ≤ 1 := by
      simpa [(node z).property,y.property] using
        norm_inner_le_norm (𝕜 := ℂ) (node z).val y.val
    unfold B born
    nlinarith [norm_nonneg ⟪(node z).val,y.val⟫_ℂ]
  have hm : 0 ≤ M := sum_nonneg fun i _ => (Charts.mids_bounds (u i)).1
  have hmu : M ≤ 2*((n:ℝ)+1) := by
    have e := sum_le_sum (s := univ) (fun i _ => (Charts.mids_bounds (u i)).2)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e
    push_cast at e
    unfold M
    linarith
  have hr : 0 ≤ R := sum_nonneg fun i _ => mul_nonneg (Charts.mids_bounds (u i)).1 (sq_nonneg _)
  have hru : R ≤ 2 := by
    have hp := sum_le_sum (s := univ) (fun i _ =>
      mul_le_mul_of_nonneg_right (Charts.mids_bounds (u i)).2 (sq_nonneg ‖rest y i‖))
    rw [← mul_sum] at hp
    unfold R
    nlinarith [frame_norm y, sq_nonneg ‖first y‖]
  have ha : |B*M - R| ≤ 2*((n:ℝ)+1) := by
    rw [abs_le]
    constructor
    · linarith [mul_nonneg hb hm, Nat.cast_nonneg (α := ℝ) n]
    · linarith [mul_le_of_le_one_left hm hbu]
  have hd := (Charts.norm_bounds u hh hz).1
  have hp : 0 < Charts.denom z u h := by linarith
  have eq : Charts.ctrl (first y) (rest y) z u h t - t*B =
      t*(h^2/4)*(B*M-R) / Charts.denom z u h := by
    rw [Charts.ctrl, raw_overlap, raw_norm, div_sub' hp.ne']
    unfold Charts.denom R M B
    ring
  rw [eq, abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_mul,
    abs_of_nonneg (show 0 ≤ t*(h^2/4) by positivity)]
  calc
    _ ≤ t*(h^2/4)*(2*((n:ℝ)+1)) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = t*(h^2*((n:ℝ)+1))*(1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)


theorem control_distance {origin : Fin (n+1) → ℂ} {N : ℕ} {h : ℝ} (hh : 0 < h)
    (c : Charts.Grid n N) (u v : Charts.Control n) :
    ‖(node (Charts.node h (Charts.greville origin h u) c)).val -
      (node (Charts.node h (Charts.greville origin h v) c)).val‖ ≤ 4*h*((n:ℝ)+1) := by
  let z := Charts.node h (Charts.greville origin h u) c
  let w := Charts.node h (Charts.greville origin h v) c
  refine (normalized_dist (raw_large z) (raw_large w)).trans ?_
  have e : ‖raw z-raw w‖^2 = ∑ i, ‖z i-w i‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [raw]
  have close (i : Fin (n+1)) : ‖z i-w i‖^2 ≤ (2*h)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Charts.close_nodes hh u v c i (origin := origin)) 2
  have bound := sum_le_sum (s := univ) fun i _ => close i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← e] at bound
  push_cast at bound
  have hsq : ‖raw z-raw w‖^2 ≤ (2*h*((n:ℝ)+1))^2 := by
    rw [mul_pow (2*h)]
    apply bound.trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (sq_nonneg _)
  have h0 : 0 ≤ 2*h*((n:ℝ)+1) := by positivity
  nlinarith [norm_nonneg (raw z-raw w)]

def chartControls {N : ℕ} (t : A → ℝ) (z : A → Pure (n+2)) (origin : Fin (n+1) → ℂ)
    (c : Charts.Grid n N) (h : ℝ) (u : Charts.Control n) (a : A) :=
  Charts.parent (first (z a)) (rest (z a)) origin h (t a) c u

theorem chart_fallback {N : ℕ} (t : A → ℝ) (z : A → Pure (n+2))
    (origin : Fin (n+1) → ℂ) (c : Charts.Grid n N) (h G w : ℝ)
    (ht : ∀ a, 0 ≤ t a) (htd : ∑ a, t a = ((n+2:ℕ):ℝ))
    (hty : ∀ y : Pure (n+2), (∑ a, t a * born y (z a)) = 1)
    (hh : 0 < h) (hs : h^2*((n:ℝ)+1) ≤ 1) (hb : Charts.box origin h N)
    (hg : (n:ℝ)+1 ≤ G)
    (hsize : (2*(4*h*((n:ℝ)+1))+2*(G*h^2))*((n+2:ℕ):ℝ) ≤ 1/4) (hw : 1/2 ≤ w) :
    let U := guarded (chartControls t z origin c h) t (G*h^2)
    (∀ a, 0 ≤ fallback U a) ∧ (∑ a, fallback U a) = 1 ∧
    (∀ i a, 0 ≤ adjust (fallback U) (U i) w a) ∧
    (∀ i, ∑ a, adjust (fallback U) (U i) w a = w) := by
  let x := fun u => node (Charts.node h (Charts.greville origin h u) c)
  let v : Charts.Control n := fun _ => (0,0)
  have hG : 0 ≤ G := by linarith [Nat.cast_nonneg (α := ℝ) n]
  apply frame_fallback _ t z x (x v) _ _ w ht htd (hty _) (fun i => control_distance hh c i v)
    (by positivity) hsize hw
  intro u a
  refine (ctrl_error (z a) _ u (ht a) hs (Charts.greville_norm hh hb u c)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (ht a)
  rw [mul_comm G]
  exact mul_le_mul_of_nonneg_left hg (sq_nonneg _)

/-- All finite Gram-positive POVMs, with the same coarse mesh choice
regardless of the number of original outcomes. -/
theorem povm_fallback {N : ℕ} (E : A → Mat (n+2)) (z₀ : Pure (n+2))
    (hE : ∀ a, positive (E a)) (hc : complete E)
    (origin : Fin (n+1) → ℂ) (c : Charts.Grid n N) (h G w : ℝ)
    (hh : 0 < h) (hs : h^2*((n:ℝ)+1) ≤ 1) (hb : Charts.box origin h N)
    (hg : (n:ℝ)+1 ≤ G)
    (hsize : (2*(4*h*((n:ℝ)+1))+2*(G*h^2))*((n+2:ℕ):ℝ) ≤ 1/4) (hw : 1/2 ≤ w) :
    let t := fun a : A × Fin (n+2) => weight (E a.1) a.2
    let z := fun a : A × Fin (n+2) => state z₀ (E a.1) a.2
    let U := guarded (chartControls t z origin c h) t (G*h^2)
    (∀ a, 0 ≤ fallback U a) ∧ (∑ a, fallback U a) = 1 ∧
    (∀ i a, 0 ≤ adjust (fallback U) (U i) w a) ∧
    (∀ i, ∑ a, adjust (fallback U) (U i) w a = w) := by
  intro t z U
  apply chart_fallback t z origin c h G w (fun a => weight_nonneg _ _) _ _ hh hs hb hg hsize hw
  · rw [Fintype.sum_prod_type]
    exact effects_mass hE hc
  · intro y
    rw [Fintype.sum_prod_type]
    exact effect_law hE hc z₀ y

theorem coarse_meas {N : ℕ} (z₀ : Pure (n+2))
    (origin : Fin (n+1) → ℂ) (c : Charts.Grid n N) (h G : ℝ) :
    Measurable (fun E : A → Mat (n+2) =>
      let t := fun a : A × Fin (n+2) => weight (E a.1) a.2
      let z := fun a : A × Fin (n+2) => state z₀ (E a.1) a.2
      fallback (guarded (chartControls t z origin c h) t (G*h^2))) := by
  apply fallback_meas.comp
  apply Measurable.of_eval
  intro u
  apply Measurable.of_eval
  intro a
  have ht := (measurable_data z₀ a.2).1.comp (show Measurable (fun E : A → Mat (n+2) => E a.1) from measurable_pi_apply a.1)
  have hz := (measurable_data z₀ a.2).2.comp (show Measurable (fun E : A → Mat (n+2) => E a.1) from measurable_pi_apply a.1)
  simp only [Function.comp_def] at ht hz
  unfold guarded chartControls Charts.parent Charts.ctrl Charts.affine first rest
  fun_prop

theorem adjusted_error (R p u e : A → ℝ) {w : ℝ}
    (hR : ∀ b, R b ∈ Set.Icc (0:ℝ) 1)
    (hp : ∑ b, p b = 1) (he : ∀ b, |u b - p b| ≤ e b) (a : A) :
    |adjust R u w a - p a| ≤ e a + ((∑ b, e b) + |1-w|) := by
  have h1 : |(∑ b, u b)-1| ≤ ∑ b, e b := by
    rw [← hp, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => he i)
  have h2 : |(∑ b, u b)-w| ≤ (∑ b, e b) + |1-w| :=
    (abs_sub_le _ 1 _).trans (add_le_add_left h1 _)
  rw [adjust, sub_right_comm]
  apply (abs_sub _ _).trans
  apply add_le_add (he a)
  rw [abs_mul, abs_of_nonneg (hR a).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hR a).2).trans h2


/-- Mixed preparations and finite POVMs carry their coordinate sigma algebras. -/
abbrev Density (d : ℕ) := {m : Mat d // positive m ∧ mass m = 1}
abbrev Measurement (d : ℕ) (O : Type) [Fintype O] :=
  {E : O → Mat d // (∀ a, positive (E a)) ∧ complete E}

variable {T Y O : Type} [MeasurableSpace Y] [Fintype O] {H : ℕ}

def lift (z : Pure d) (P : Public.Step (Pure d) Y (O × Fin d) T H) :
    Public.Step (Density d) Y O T H where
  enc t m k := ∑ l, weight m.val l * P.enc t (state z m.val l) k
  dec t y k o := ∑ l, P.dec t y k (o,l)
  em t k := by
    apply Finset.measurable_sum
    intro l _
    have m : Measurable (fun m : Density d => m.val) := measurable_subtype_coe
    exact ((measurable_data z l).1.comp m).mul
      ((P.em t k).comp ((measurable_data z l).2.comp m))
  dm t k o := Finset.measurable_sum univ fun l _ => P.dm t k (o,l)
  ep t m k := sum_nonneg fun l _ => mul_nonneg (weight_nonneg _ _) (P.ep _ _ _)
  dp t y k o := sum_nonneg fun l _ => P.dp _ _ _ _
  et t m := by
    rw [sum_comm]
    simp_rw [← mul_sum, P.et, mul_one]
    exact weight_sum m.property.1 m.property.2
  dt t y k := by
    rw [← Fintype.sum_prod_type (P.dec t y k)]
    exact P.dt t y k

theorem lift_response (z : Pure d) (P : Public.Step (Pure d) Y (O × Fin d) T H)
    (t : T) (m : Density d) (y : Y) (o : O) :
    (lift z P).response m y o t =
      ∑ k, weight m.val k * ∑ l, P.response (state z m.val k) y (o,l) t := by
  simp only [Public.Step.response, lift, sum_mul]
  simp only [mul_sum, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem lift_exact {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : Ω → ℕ} {B : Ω → Type} (tbl : ∀ w, B w) (z : Pure d)
    (P : ∀ w, Public.Step (Pure d) (Measurement d O) (O × Fin d) (B w) (L w))
    (m : Density d) (E : Measurement d O) (o : O)
    (hm : ∀ x l, Measurable (fun w => (P w).response x E (o,l) (tbl w)))
    (hex : ∀ x l, (∫ w, (P w).response x E (o,l) (tbl w) ∂μ) =
      weight (E.val o) l * born x (state z (E.val o) l)) :
    (∫ w, (lift z (P w)).response m E o (tbl w) ∂μ) = traceProduct m.val (E.val o) := by
  have hi (x l) : Integrable (fun w => (P w).response x E (o,l) (tbl w)) μ :=
    bounded_integrable (hm x l) fun w => (P w).range _ _ _ _
  simp_rw [lift_response]
  rw [integral_finsetSum, mixed_born m.property.1 (E.property.1 o) z]
  · apply sum_congr rfl
    intro k _
    rw [integral_const_mul, integral_finsetSum _ (fun l _ => hi (state z m.val k) l)]
    simp_rw [hex]
  · intro k _
    exact (integrable_finsetSum _ fun l _ => hi (state z m.val k) l).const_mul _

end PaperOne.POVM
end
end

section
-- Mixed
open MeasureTheory Finset Filter Topology
noncomputable section
namespace PaperOne.Public
open PaperOne.POVM

variable {d : ℕ} {I : ℕ → Type} [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)]
    {L : ℕ → ℕ}

abbrev Family (d : ℕ) (I : ℕ → Type) [∀ r, Fintype (I r)] (L : ℕ → ℕ) :=
  ∀ k, System (Pure d) (Measurement d (Fin k)) (Fin k × Fin d) I L

variable (z : Pure d) (s : Family d I L)

def alice (w : Seed (Table I L)) (m : Density d) :=
  (POVM.lift z ((s 1).step w.level)).enc w.table m

def bob (k : ℕ) (w : Seed (Table I L)) (E : Measurement d (Fin k)) :=
  (POVM.lift z ((s k).step w.level)).dec w.table E

theorem alice_law (w : Seed (Table I L)) (m : Density d) :
    (∀ i, 0 ≤ alice z s w m i) ∧ ∑ i, alice z s w m i = 1 :=
  ⟨(POVM.lift z ((s 1).step w.level)).ep _ _, (POVM.lift z ((s 1).step w.level)).et _ _⟩

theorem bob_law (k : ℕ) (w : Seed (Table I L)) (E : Measurement d (Fin k)) (i : Fin (L w.level)) :
    (∀ o, 0 ≤ bob z s k w E i o) ∧ ∑ o, bob z s k w E i o = 1 :=
  ⟨(POVM.lift z ((s k).step w.level)).dp _ _ _, (POVM.lift z ((s k).step w.level)).dt _ _ _⟩

theorem alice_m (j : ℕ) :
    Measurable (fun a : Seed (Table I L) × Density d =>
      if h : j < L a.1.level then alice z s a.1 a.2 ⟨j,h⟩ else 0) := by
  apply measurable_from_prod_countable_right
  intro w
  by_cases h : j < L w.level
  · simp only [dite_eq_left h]
    exact (POVM.lift z ((s 1).step w.level)).em w.table ⟨j,h⟩
  · simp only [dite_eq_right h]; exact measurable_const

theorem bob_m (k j : ℕ) (o : Fin k) :
    Measurable (fun a : Seed (Table I L) × Measurement d (Fin k) =>
      if h : j < L a.1.level then bob z s k a.1 a.2 ⟨j,h⟩ o else 0) := by
  apply measurable_from_prod_countable_right
  intro w
  by_cases h : j < L w.level
  · simp only [dite_eq_left h]
    exact (POVM.lift z ((s k).step w.level)).dm w.table ⟨j,h⟩ o
  · simp only [dite_eq_right h]; exact measurable_const

/-- A single alphabet, encoder and probability space for all outcome counts.
Only the receiver sees the POVM and its arity. -/
theorem all_measurements (hd : 4 ≤ d) {A : ℝ} (ha : 1 ≤ A)
    (cost : ∀ r, (L r:ℝ) ≤ A * ((4:ℝ)^((d:ℝ)-2))^r)
    (same : ∀ k, (s k).a = (s 1).a)
    (enc : ∀ k n, ((s k).step n).enc = ((s 1).step n).enc)
    (f : ∀ k, Pure d → Measurement d (Fin k) → Fin k × Fin d → ℕ → ℝ)
    (base : ∀ k x y o, (1-(s k).a) * (s k).base.response x y o () = f k x y o 0)
    (delta : ∀ k x y o r, mass (s k).a (r+1) * (s k).target x y o r =
      f k x y o (r+1) - f k x y o r)
    (lim : ∀ k x y o, Tendsto (f k x y o) atTop
      (𝓝 (weight (y.val o.1) o.2 * born x (state z (y.val o.1) o.2)))) :
    Tail (s 1).law.law (fun w => L w.level) (1/((d:ℝ)-2)) ∧
      ∀ k (m : Density d) (E : Measurement d (Fin k)) (o : Fin k),
      (∫ w : Seed (Table I L), ∑ i, alice z s w m i * bob z s k w E i o ∂(s 1).law.law) =
        traceProduct m.val (E.val o) := by
  refine ⟨(s 1).law.cost hd L ha cost, ?_⟩
  intro k m E o
  have law_eq : (s k).law = (s 1).law := by
    unfold System.law publicLaw
    congr 1
    exact same k
  have e (w : Seed (Table I L)) :
      (∑ i, alice z s w m i * bob z s k w E i o) =
        (POVM.lift z ((s k).step w.level)).response m E o w.table := by
    simp only [alice, bob, POVM.lift, Step.response, enc k]
  simp_rw [e]
  refine lift_exact (μ := (s 1).law.law) (L := fun w : Seed (Table I L) => L w.level) (B := fun w => Table I L w.level) Seed.table z
    (fun w => (s k).step w.level) m E o (fun _ _ => measurable_of_countable _) ?_
  intro x l
  rw [← law_eq]
  exact (s k).exact x E (o,l) _ _ (base k x E (o,l)) (delta k x E (o,l)) (lim k x E (o,l))
end PaperOne.Public
end
end

section
-- ZeroSupport
open MeasureTheory Filter Topology
noncomputable section
namespace PaperOne.Radial
variable {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]
    {μ : Measure X} {ν : Measure G} {d : ℕ}

/-- A locality test independent of the phase-sensitive encoder. -/
def zeroCut (F B : X → ℝ) (x : X) := if F x = 0 then B x else 0

theorem support_from_angle (hd : 4 ≤ d) {F B : X → ℝ}
    (a : AngleData d μ ν (zeroCut F B) F (∫ x, (zeroCut F B x)^2 ∂μ))
    (hi : Integrable (fun x => (zeroCut F B x)^2) μ) :
    ∀ᵐ x ∂μ, F x = 0 → B x = 0 := by
  have h := angular_locality hd a (Eventually.of_forall fun x => by
    unfold zeroCut
    split <;> simp_all only [mul_zero, zero_mul])
  have e := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun x => sq_nonneg (zeroCut F B x))) hi).mp h
  filter_upwards [e] with x hx
  intro hF
  simpa [zeroCut,hF] using hx

theorem phase_free_moments (hd : 4 ≤ d) (ν : Measure G) (A : X → ℝ)
    (F : ℕ → X → ℝ) (c : ℕ → ℝ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ A x ∧ 0 ≤ F 0 x)
    (hi : Integrable (fun x => A x * F 0 x) μ)
    (hz : ∫ x, A x * F 0 x ∂μ = 0)
    (hr : ∀ r, 2*r ≤ d-2 → HasSum (fun n => c n * D d n 0 * (eig d n)^r)
      (∫ x, A x * F r x ∂μ))
    (hstep : ∀ r, 2*(r+1) ≤ d-2 →
      let T := zeroCut (F r) (F (r+1))
      Integrable (fun x => (T x)^2) μ ∧
      Nonempty (AngleData d μ ν T (F r) (∫ x, (T x)^2 ∂μ))) :
    localMoments d c := by
  have van (r : ℕ) (e : 2*r ≤ d-2) : ∀ᵐ x ∂μ, A x * F r x = 0 := by
    induction r with
    | zero =>
      exact (integral_eq_zero_iff_of_nonneg_ae
        (hn.mono fun _ h => mul_nonneg h.1 h.2) hi).mp hz
    | succ r ih =>
      obtain ⟨hint,⟨a⟩⟩ := hstep r e
      filter_upwards [ih (by omega),support_from_angle hd a hint] with x hx hk
      rcases mul_eq_zero.mp hx with h|h
      · rw [h, zero_mul]
      · rw [hk h,mul_zero]
  intro r _ e
  have h := hr r e
  rw [integral_eq_zero_of_ae (van r e)] at h
  exact h
open scoped PaperOne.Frame
/-- The required diagonal correlation is only tested on ray functions when F
is invariant. A itself may depend arbitrarily on the representative. -/
theorem phase_free_haar (hd : 4 ≤ d) (A : Pure d → ℝ)
    (F : ℕ → Pure d → ℝ) (coeff : ℕ → ℝ)
    (hn : ∀ᵐ x ∂Frame.sphereLaw hd, 0 ≤ A x ∧ 0 ≤ F 0 x)
    (hz : ∫ x, A x * F 0 x ∂Frame.sphereLaw hd = 0)
    (hs : ∀ r, 2*r ≤ d-2 →
      Moment (Frame.sphereLaw hd) (fun n => coeff n * smooth d r n) (fun x => A x * F r x))
    (hp : ∀ r, 2*(r+1) ≤ d-2 → Nonempty
      (LevelPairs hd r (fun x => if F r x = 0 then 1 else 0) (F r) (F (r+1)))) :
    localMoments d coeff := by
  refine phase_free_moments hd (Frame.tripleLaw d) A F coeff hn (hs 0 (by omega)).int hz ?_ ?_
  · intro r e
    exact (hs r e).sum.congr_fun fun n => by rw [smooth, mul_assoc]
  · intro r e
    obtain ⟨p⟩ := hp r e
    have ha := angle_data hd e p.ha p.hb p.hw p.hb' p.hw' p.hn p.hl.sum
    have eq : (fun x => (if F r x = 0 then (1:ℝ) else 0) * F (r+1) x) =
        zeroCut (F r) (F (r+1)) := by
      funext x; unfold zeroCut; split <;> simp
    have eq2 : (fun x => (if F r x = 0 then (1:ℝ) else 0) * F (r+1) x * F (r+1) x) =
        fun x => (zeroCut (F r) (F (r+1)) x)^2 := by
      funext x; unfold zeroCut; split <;> simp [sq]
    have hi := p.hl.int
    rw [eq2] at hi
    rw [eq2, eq] at ha
    exact ⟨hi,ha⟩
end PaperOne.Radial
end
end

section
-- Connect
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace PaperOne.Frame
noncomputable section
namespace PaperOne.Harmonics

variable {d : ℕ} {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {p : ℕ → U → H} {hd : 4 ≤ d}

/-- A realization of the angular pair laws on a real Hilbert space
of ray functions. The probe action is required only on monomials. -/
structure Realization (p : ℕ → U → H) (hd : 4 ≤ d) where
  rep : H → (Pure d → ℝ) → Prop
  op : ∀ t : ℝ, t ∈ Icc (0:ℝ) 1 → H →L[ℝ] H
  sym : ∀ t ht x y, ⟪op t ht x,y⟫ = ⟪x,op t ht y⟫
  con : ∀ t ht x, ‖op t ht x‖ ≤ ‖x‖
  action : ∀ t ht n u, op t ht (p n u) =
      ∑ i ∈ Finset.range (n+1), weight d n i t • mixed p u i (n-i)
  approx : ∀ t ht x, op t ht x ∈ closure (⋃ n, (levels p n : Set H))
  diag : ∀ x y A B, rep x A → rep y B →
    Integrable (fun a => A a * B a) (Frame.sphereLaw hd) ∧
    (∫ a, A a * B a ∂Frame.sphereLaw hd) = ⟪x,y⟫
  pair : ∀ t ht x y A B, rep x A → rep y B →
    Integrable (fun a => A a.1 * B a.2) (Frame.pairLaw hd t ht) ∧
    (∫ a, A a.1 * B a.2 ∂Frame.pairLaw hd t ht) = ⟪x,op t ht y⟫

namespace Realization
variable (M : Realization p hd)

theorem corr {x y : H} {A B : Pure d → ℝ} (hx : M.rep x A) (hy : M.rep y B) (fix : M.op 1 ⟨by norm_num,le_rfl⟩ y = y) :
    Radial.Correlation hd A B (coeff (levels p) x y) := by
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := all_overlaps p hd x y (M.op t ht) t
    (M.sym t ht) (M.con t ht) (M.action t ht) (M.approx t ht x)
  constructor
  · obtain ⟨hi,he⟩ := M.diag x y A B hx hy
    refine ⟨hi,?_⟩
    rw [he]
    simpa only [Radial.at_one hd, mul_one, fix] using h 1 ⟨by norm_num,le_rfl⟩
  · intro t ht
    obtain ⟨hi,he⟩ := M.pair t ht x y A B hx hy
    refine ⟨hi,?_⟩
    rw [he]
    exact h t ht

theorem right_coeff {r : ℕ} {y v : H}
    (hv : ∀ n, layer (levels p) n v = Radial.smooth d r n • layer (levels p) n y)
    (x : H) :
    coeff (levels p) x v = fun n => coeff (levels p) x y n * Radial.smooth d r n := by
  funext n
  rw [coeff, hv n, real_inner_smul_right, coeff, mul_comm]

theorem self_coeff {r : ℕ} {y v : H}
    (hv : ∀ n, layer (levels p) n v = Radial.smooth d r n • layer (levels p) n y) :
    coeff (levels p) v v = fun n => coeff (levels p) y y n * Radial.smooth d r n ^ 2 := by
  funext n
  rw [coeff, hv n, real_inner_smul_right, real_inner_smul_left, coeff]
  ring

theorem level_pairs {r : ℕ} {y v w z : H} {A F G : Pure d → ℝ}
    (hf : M.rep v F) (hg : M.rep w G) (ht : M.rep z (fun a => A a * G a))
    (fv : M.op 1 ⟨by norm_num,le_rfl⟩ v = v) (fw : M.op 1 ⟨by norm_num,le_rfl⟩ w = w)
    (fz : M.op 1 ⟨by norm_num,le_rfl⟩ z = z)
    (hv : ∀ n, layer (levels p) n v = Radial.smooth d r n • layer (levels p) n y)
    (hw : ∀ n, layer (levels p) n w = Radial.smooth d (r+1) n • layer (levels p) n y) :
    Nonempty (Radial.LevelPairs hd r A F G) := by
  have h1 := M.corr ht hf fv
  have h2 := M.corr hf hf fv
  have h3 := (M.corr ht hg fw).diag
  rw [right_coeff hv] at h1
  rw [self_coeff hv] at h2
  rw [right_coeff hw] at h3
  refine ⟨⟨_, coeff (levels p) z y, coeff (levels p) y y,
    (mass _ (nested p) z y).1, (mass _ (nested p) y y).1, ?_,
    M.corr ht ht fz,h1,h2,h3⟩⟩
  intro n
  exact real_inner_self_nonneg

theorem locality {x y : H} {A : Pure d → ℝ}
    (hx : M.rep x A)
    (v : ℕ → H) (F : ℕ → Pure d → ℝ)
    (hf : ∀ r, 2*r ≤ d-2 → M.rep (v r) (F r))
    (fix : ∀ r, 2*r ≤ d-2 → M.op 1 ⟨by norm_num,le_rfl⟩ (v r) = v r)
    (hv : ∀ r, 2*r ≤ d-2 →
      ∀ n, layer (levels p) n (v r) = Radial.smooth d r n • layer (levels p) n y)
    (hp : ∀ r, 2*(r+1) ≤ d-2 → ∃ z, M.rep z
      (fun a => (if F r a = 0 then 1 else 0) * F (r+1) a) ∧ M.op 1 ⟨by norm_num,le_rfl⟩ z = z)
    (hn : ∀ᵐ a ∂Frame.sphereLaw hd, 0 ≤ A a ∧ 0 ≤ F 0 a)
    (hz : ⟪x,M.op 0 ⟨le_rfl,by norm_num⟩ y⟫ = 0) :
    Radial.localMoments d (coeff (levels p) x y) := by
  have hs (r : ℕ) (hr : 2*r ≤ d-2) :
      Radial.Moment (Frame.sphereLaw hd)
        (fun n => coeff (levels p) x y n * Radial.smooth d r n)
        (fun a => A a * F r a) := by
    have h := (M.corr hx (hf r hr) (fix r hr)).diag
    rw [right_coeff (hv r hr)] at h
    exact h
  refine Radial.phase_free_haar hd A F _ hn ?_ hs ?_
  · have h := all_overlaps p hd x y (M.op 0 ⟨le_rfl,by norm_num⟩) 0
      (M.sym _ _) (M.con _ _) (M.action _ _) (M.approx _ _ x)
    rw [hz] at h
    simp only [Radial.at_zero] at h
    have h' := (hs 0 (by omega)).sum
    simp only [Radial.smooth, pow_zero, mul_one] at h'
    exact h'.unique h
  · intro r hr
    obtain ⟨z,hz',fz⟩ := hp r hr
    have hr' : 2*r ≤ d-2 := by omega
    exact M.level_pairs (hf r hr') (hf _ hr) hz' (fix r hr') (fix _ hr) fz
      (hv r hr') (hv _ hr)

/-- The unresolved inputs concern the realization, representative
choice, and spectral synthesis. No locality hypothesis is taken. -/
structure Lift (A B : Pure d → ℝ) where
  x : H
  y : H
  hx : M.rep x A
  mass_bound : ‖x‖ * ‖y‖ ≤ Real.sqrt (∫ g, A (Frame.x hd g) ∂Frame.law d)
  identify : ∀ i, (∫ g, A (Frame.x hd g) *
      B (Frame.y hd (Frame.t i) (Frame.t_mem i) g) ∂Frame.law d) =
    ⟪x,M.op (Frame.t i) (Frame.t_mem i) y⟫
  v : ℕ → H
  F : ℕ → Pure d → ℝ
  hf : ∀ r, 2*r ≤ d-2 → M.rep (v r) (F r)
  fix : ∀ r, 2*r ≤ d-2 → M.op 1 ⟨by norm_num,le_rfl⟩ (v r) = v r
  hv : ∀ r, 2*r ≤ d-2 →
      ∀ n, layer (levels p) n (v r) = Radial.smooth d r n • layer (levels p) n y
  hp : ∀ r, 2*(r+1) ≤ d-2 → ∃ z, M.rep z
      (fun a => (if F r a = 0 then 1 else 0) * F (r+1) a) ∧ M.op 1 ⟨by norm_num,le_rfl⟩ z = z
  hn : ∀ᵐ b ∂Frame.sphereLaw hd, 0 ≤ A b ∧ 0 ≤ F 0 b

theorem expansion_from_lift
    (lift : ∀ A B : Pure d → ℝ, Measurable A → Measurable B →
      (∀ a, A a ∈ Icc (0:ℝ) 1) → (∀ b, B b ∈ Icc (0:ℝ) 1) →
      Nonempty (M.Lift A B)) : Frame.Expansion hd := by
  intro A B ha hb ra rb f hz
  obtain ⟨l⟩ := lift A B ha hb ra rb
  have hm := mass _ (nested p) l.x l.y
  refine ⟨_,hm.1,hm.2.trans l.mass_bound,?_,?_⟩
  · intro i
    apply (l.identify i).trans
    exact (all_overlaps p hd l.x l.y (M.op (Frame.t i) (Frame.t_mem i)) _
      (M.sym _ _) (M.con _ _) (M.action _ _) (M.approx _ _ _)).tsum_eq.symm
  · exact M.locality l.hx l.v l.F l.hf l.fix l.hv l.hp l.hn ((l.identify 0).symm.trans hz)
end Realization
end PaperOne.Harmonics
end
end

section
-- Synthesis
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace PaperOne.Harmonics
variable {d : ℕ} {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {p : ℕ → U → H} {hd : 4 ≤ d}
namespace Realization
variable (M : Realization p hd)

theorem mode (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : H) (n : ℕ) :
    M.op t ht (layer (levels p) n x) = Radial.J d n 0 t • layer (levels p) n x :=
  eigen _ (nested p) _ _ (M.sym t ht)
    (triangular p _ _ (triangular_moment p hd _ _ (M.action t ht))) (empty p) n x

theorem orth (p : ℕ → U → H) (x y : H) (i j : ℕ) (h : i ≠ j) :
    ⟪layer (levels p) i x,layer (levels p) j y⟫ = 0 := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [real_inner_comm]
    exact ortho _ (nested p) j y (nested p h (in_layer _ (nested p) i x))
  · exact ortho _ (nested p) i x (nested p h (in_layer _ (nested p) j y))

theorem synthesis (p : ℕ → U → H) (hd : 4 ≤ d) (y : H) (r : ℕ) (hr : 2*r ≤ d-2) :
    ∃ v : H, ∀ x : H, ⟪x,v⟫ = ∑' n, ⟪x,layer (levels p) n y⟫ * Radial.smooth d r n := by
  let u := fun (x : H) (n : ℕ) => ⟪x,layer (levels p) n y⟫ * Radial.smooth d r n
  have summ (x : H) : Summable (u x) := by
    unfold u
    simp_rw [pairing _ (nested p)]
    exact Radial.smooth_summable hd hr (mass _ (nested p) x y).1
  let f : H →ₗ[ℝ] ℝ := {
    toFun x := ∑' n, u x n
    map_add' x z := by
      rw [← (summ x).tsum_add (summ z)]
      simp only [u, inner_add_left, add_mul]
    map_smul' c x := by
      simp only [u, real_inner_smul_left, RingHom.id_apply, smul_eq_mul, mul_assoc, tsum_mul_left]
  }
  have hb : 0 ≤ Radial.budget d r :=
    (abs_nonneg _).trans (Radial.smoothing hd hr 0)
  have bound (x : H) : ‖f x‖ ≤ (‖y‖ * Radial.budget d r) * ‖x‖ := by
    change ‖∑' n, u x n‖ ≤ _
    rw [Real.norm_eq_abs]
    unfold u
    simp_rw [pairing _ (nested p)]
    have h := mass _ (nested p) x y
    exact (paired_remainder _ _ hb h.1 h.2 (Radial.smoothing hd hr)).trans (le_of_eq (by ring))
  let g : StrongDual ℝ H := f.mkContinuous _ bound
  refine ⟨(InnerProductSpace.toDual ℝ H).symm g, fun x => ?_⟩
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rfl

theorem smoothed (y : H) (r : ℕ) (hr : 2*r ≤ d-2) :
    ∃ v : H, M.op 1 (right_mem_Icc.mpr zero_le_one) v = v ∧
      (∀ n, layer (levels p) n v = Radial.smooth d r n • layer (levels p) n y) ∧
      (r = 0 → v = M.op 0 ⟨le_rfl, by norm_num⟩ y) := by
  obtain ⟨v,h⟩ := synthesis p hd y r hr
  refine ⟨v,?_,?_,?_⟩
  · apply ext_inner_left ℝ
    intro x
    rw [← M.sym 1 (right_mem_Icc.mpr zero_le_one) x v, h, h]
    apply tsum_congr
    intro n
    rw [M.sym 1 (right_mem_Icc.mpr zero_le_one), M.mode 1 (right_mem_Icc.mpr zero_le_one), Radial.at_one hd, one_smul]
  · intro n
    apply ext_inner_left ℝ
    intro x
    rw [pairing _ (nested p), real_inner_smul_right, pairing _ (nested p)]
    have he : coeff (levels p) x v n = ⟪layer (levels p) n x,v⟫ := by
      rw [real_inner_comm, pairing _ (nested p)]
      exact real_inner_comm _ _
    rw [he, h, tsum_eq_single n]
    · unfold coeff
      ring
    · intro j hj
      rw [orth p x y n j (Ne.symm hj), zero_mul]
  · rintro rfl
    apply ext_inner_left ℝ
    intro x
    rw [h, ← (all_overlaps p hd x y (M.op 0 ⟨le_rfl, by norm_num⟩) 0
      (M.sym _ _) (M.con _ _) (M.action _ _) (M.approx _ _ _)).tsum_eq]
    simp only [Radial.smooth, pow_zero, mul_one, pairing _ (nested p), Radial.at_zero]
end Realization
end PaperOne.Harmonics
end
end

section
-- Assembly
open MeasureTheory Filter Topology Finset
noncomputable section
namespace PaperOne.Public
open PaperOne.POVM

variable {X Y O : Type} [MeasurableSpace X] [MeasurableSpace Y] [Fintype O]
  {I : ℕ → Type} [∀ r, Fintype (I r)]
  {L : ℕ → ℕ}

def Nodes (I : ℕ → Type) (L : ℕ → ℕ) : ℕ → Type
  | 0 => Fin (L 0)
  | r+1 => I r

instance nodes (I : ℕ → Type) [∀ r, Fintype (I r)] (L : ℕ → ℕ) (n : ℕ) :
    Fintype (Nodes I L n) := by
  cases n <;> rw [Nodes] <;> infer_instance

def sender (s : System X Y O I L) (x : X) : ∀ r, Nodes I L r → ℝ
  | 0 => s.base.enc () x
  | r+1 => (s.fine r).v x

theorem sender_probability (s : System X Y O I L) (x : X) (r : ℕ) :
    (∀ i, 0 ≤ sender s x r i) ∧ (∑ i, sender s x r i) = 1 := by
  cases r with
  | zero => exact ⟨s.base.ep () x,s.base.et () x⟩
  | succ r => exact ⟨(s.fine r).vp x,(s.fine r).vt x⟩

def cumulative (s : System X Y O I L) (x : X)
    (R : O → ℝ) (U : ∀ r, Nodes I L r → O → ℝ) (o : O) (r : ℕ) :=
  ∑ i, sender s x r i * adjust R (U r i) (1-s.a/4^r) o

theorem base_eq (s : System X Y O I L) (x : X) (y : Y)
    (R : O → ℝ) (U : ∀ r, Nodes I L r → O → ℝ) (o : O)
    (h : ∀ i, (1-s.a)*s.base.dec () y i o = adjust R (U 0 i) (1-s.a) o) :
    (1-s.a) * s.base.response x y o () = cumulative s x R U o 0 := by
  unfold Step.response cumulative
  rw [mul_sum, pow_zero, div_one]
  change (∑ i : Fin (L 0), _ ) = ∑ i : Fin (L 0), s.base.enc () x i * adjust R (U 0 i) (1-s.a) o
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm, h]

theorem difference (s : System X Y O I L) (x : X) (y : Y)
    (R : O → ℝ) (U : ∀ r, Nodes I L r → O → ℝ) (o : O) (r : ℕ)
    (W : I r → Nodes I L r → ℝ)
    (hw : ∀ j, ∑ i, W j i = 1) (hr : (s.fine r).r y = R)
    (compat : ∀ i, sender s x r i = ∑ j, (s.fine r).v x j * W j i)
    (inc : ∀ j b, mass s.a (r+1) * (s.fine r).q y b j =
      U (r+1) j b - ∑ i, W j i * U r i b) :
    mass s.a (r+1) * s.target x y o r =
      cumulative s x R U o (r+1) - cumulative s x R U o r := by
  have scale : (1-s.a/4^(r+1)) - (1-s.a/4^r) = mass s.a (r+1) := by
    rw [mass, div_pow, one_pow, pow_succ]
    ring
  unfold System.target cumulative
  rw [hr, mul_sum, ← transport _ _ _ compat]
  change _ = (∑ j : I r, (s.fine r).v x j * adjust R (U (r+1) j) (1-s.a/4^(r+1)) o) - _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← mul_sub, mul_left_comm, adjust_increment R (U r) (U (r+1) j) (W j) _ _
    (fun b => (s.fine r).q y b j) (hw j) (by intro a; rw [scale, inc]) o, scale]
  unfold Compress.fill adjust
  ring

theorem cumulative_limit (s : System X Y O I L) (x : X)
    (R : O → ℝ) (U : ∀ r, Nodes I L r → O → ℝ) (p : O → ℝ)
    (hp : ∑ a, p a = 1)
    (hu : ∀ a, Tendsto (fun r => ∑ i, sender s x r i * U r i a) atTop (𝓝 (p a)))
    (o : O) : Tendsto (cumulative s x R U o) atTop (𝓝 (p o)) := by
  have lim := tendsto_finsetSum univ (fun a _ => hu a)
  rw [hp] at lim
  have z : Tendsto (fun r : ℕ => s.a / 4^r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4⁻¹)
        (by norm_num)).const_mul s.a
  have e := (hu o).sub ((lim.sub (tendsto_const_nhds (x := (1:ℝ)) |>.sub z)).mul_const (R o))
  simp only [sub_zero, sub_self, zero_mul] at e
  refine e.congr' (Eventually.of_forall ?_)
  intro r
  unfold cumulative adjust
  simp only [mul_sub, ← mul_assoc, sum_sub_distrib]
  rw [← sum_mul, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, (sender_probability s x r).2, one_mul, one_mul]
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset O))]


theorem guard_limit (s : System X Y O I L) (x : X)
    (P : ∀ r, Nodes I L r → ℝ) (p C : ℝ)
    (hp : ∀ r, ∑ i, sender s x r i * P r i = p)
    (hn : ∀ r i, -(C/4^r) ≤ P r i) (hc : 0 ≤ C) :
    Tendsto (fun r => ∑ i, sender s x r i * max (P r i - C/4^r) 0) atTop (𝓝 p) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z : Tendsto (fun r : ℕ => C / 4^r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 4⁻¹)
        (by norm_num)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z
    (fun r => norm_nonneg _) ?_
  intro r
  dsimp only
  rw [Real.norm_eq_abs, ← hp r, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, sender s x r i * (C / 4^r) := by
      apply sum_le_sum
      intro i _
      have hv := (sender_probability s x r).1 i
      rw [← mul_sub, abs_mul, abs_of_nonneg hv]
      apply mul_le_mul_of_nonneg_left _ hv
      have hc' : 0 ≤ C / 4^r := by positivity
      apply abs_le.mpr
      exact ⟨by linarith [le_max_left (P r i-C/4^r) 0],
        sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith [hn r i]))⟩
    _ = _ := by rw [← sum_mul, (sender_probability s x r).2, one_mul]

structure Controls (s : System X Y O I L) (x : X) (y : Y) (p : O → ℝ) where
  R : O → ℝ
  P : ∀ r, Nodes I L r → O → ℝ
  C : O → ℝ
  W : ∀ r, I r → Nodes I L r → ℝ
  prob : ∑ a, p a = 1
  eval : ∀ r a, ∑ i, sender s x r i * P r i a = p a
  lower : ∀ r i a, -(C a/4^r) ≤ P r i a
  nonneg : ∀ a, 0 ≤ C a
  start : ∀ i a, (1-s.a)*s.base.dec () y i a =
    adjust R (fun b => max (P 0 i b - C b/4^0) 0) (1-s.a) a
  reserve : ∀ r, (s.fine r).r y = R
  total : ∀ r j, ∑ i, W r j i = 1
  compat : ∀ r i, sender s x r i = ∑ j, (s.fine r).v x j * W r j i
  delta : ∀ r j b, mass s.a (r+1) * (s.fine r).q y b j =
    max (P (r+1) j b - C b/4^(r+1)) 0 - ∑ i, W r j i * max (P r i b - C b/4^r) 0

variable [∀ r, DecidableEq (I r)]

theorem Controls.exact {s : System X Y O I L} {x : X} {y : Y} {p : O → ℝ}
    (c : Controls s x y p) (o : O) :
    (∫ w, s.signal x y o w ∂s.law.law) = p o := by
  let U := fun r (i : Nodes I L r) (b : O) => max (c.P r i b - c.C b/4^r) 0
  apply s.exact x y o (cumulative s x c.R U o) _
    (base_eq s x y c.R U o (fun i => c.start i o))
    (fun r => difference s x y c.R U o r (c.W r) (c.total r) (c.reserve r)
      (c.compat r) (c.delta r))
  apply cumulative_limit s x c.R U p c.prob _ o
  intro a
  exact guard_limit s x (fun r i => c.P r i a) (p a) (c.C a)
    (fun r => c.eval r a) (fun r i => c.lower r i a) (c.nonneg a)
end PaperOne.Public
end
end

section
-- Numerator
open Finset
noncomputable section
namespace PaperOne.Numerator
open Charts Tensor
variable {n N : ℕ}

abbrev Weights (n : ℕ) := Fin (n+1) → Point 3 → ℝ
def weight (p : Weights n) (u : Control n) := ∏ k, p k (u k)

def swap (i : Fin (n+1)) (x : Control n × Point 3) : Control n × Point 3 :=
  (Function.update x.1 i x.2, x.1 i)

theorem twice (i : Fin (n+1)) : Function.Involutive (swap i) := by
  intro x
  simp [swap]

theorem refresh (p : Weights n) (hp : ∀ i, ∑ j, p i j = 1)
    (f : Control n → ℝ) (i : Fin (n+1)) :
    (∑ u, weight p u * f u) =
    ∑ u, weight p u * ∑ j, p i j * f (Function.update u i j) := by
  let g (x : Control n × Point 3) := weight p x.1 * (p i x.2 * f x.1)
  let l (x : Control n × Point 3) := weight p x.1 * (p i x.2 * f (swap i x).1)
  have e : ∑ x, g x = ∑ x, l x := by
    apply Fintype.sum_equiv (twice i).toPerm
    intro x
    change g x = l (swap i x)
    unfold g l
    rw [twice i x]
    simp only [swap,weight]
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ
      (fun k => p k (Function.update x.1 i x.2 k)) (mem_univ i), Function.update_self]
    have he : (∏ k ∈ univ.erase i, p k (Function.update x.1 i x.2 k)) =
        ∏ k ∈ univ.erase i, p k (x.1 k) := by
      apply prod_congr rfl
      intro k hk
      rw [Function.update_of_ne (mem_erase.mp hk).1]
    rw [he]
    ring
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simpa only [g,l,swap,← mul_sum,← sum_mul,hp,one_mul] using e

def Q (a : ℂ) (y z : Fin (n+1) → ℂ) (r : Fin (n+1) → ℝ) :=
  ‖affine a y z‖^2 - ∑ k, r k * ‖y k‖^2

theorem expand (a y z : ℂ) (r : ℝ) :
    ‖a+y*z‖^2 - r*‖y‖^2 = ‖a‖^2 + 2*(a.re*y.re + a.im*y.im)*z.re +
      2*(a.im*y.re-a.re*y.im)*z.im + ‖y‖^2*(‖z‖^2-r) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]
  ring

theorem average (p : Weights n) (hp : ∀ i, ∑ j, p i j = 1)
    (a : ℂ) (y : Fin (n+1) → ℂ) (z : Fin (n+1) → Point 3 → ℂ) (r : Weights n)
    (b : Fin (n+1) → ℂ) (s : Fin (n+1) → ℝ)
    (hr : ∀ i, ∑ j, p i j * (z i j).re = (b i).re)
    (hi : ∀ i, ∑ j, p i j * (z i j).im = (b i).im)
    (hs : ∀ i, ∑ j, p i j * (‖z i j‖^2 - r i j) = ‖b i‖^2 - s i) :
    (∑ u : Control n, weight p u * Q a y (fun k => z k (u k)) (fun k => r k (u k))) =
      Q a y b s := by
  let Z := fun (S : Finset (Fin (n+1))) (u : Control n) k => if k ∈ S then z k (u k) else b k
  let R := fun (S : Finset (Fin (n+1))) (u : Control n) k => if k ∈ S then r k (u k) else s k
  suffices h : ∀ S, ∑ u, weight p u * Q a y (Z S u) (R S u) = Q a y b s by
    simpa [Z,R] using h univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    have e : ∑ u, weight p u = 1 := by unfold weight; rw [← Fintype.prod_sum p]; simp [hp]
    simp [Z,R,← sum_mul,e]
  | @insert i S hiS ih =>
    rw [refresh p hp _ i, ← ih]
    apply sum_congr rfl
    intro u _
    congr 1
    let A := a + ∑ k ∈ univ.erase i, y k * Z S u k
    let D := ∑ k ∈ univ.erase i, R S u k * ‖y k‖^2
    have part (z' : Fin (n+1) → ℂ) (r' : Fin (n+1) → ℝ)
        (ez : ∀ k, k ≠ i → z' k = Z S u k)
        (er : ∀ k, k ≠ i → r' k = R S u k) :
        Q a y z' r' = ‖A + y i * z' i‖^2 - r' i * ‖y i‖^2 - D := by
      have ea : affine a y z' = A + y i * z' i := by
        unfold affine A
        rw [← add_sum_erase univ (fun k => y k * z' k) (mem_univ i), add_comm (y i * z' i), ← add_assoc]
        congr 2
        apply sum_congr rfl
        intro k hk
        rw [ez k (mem_erase.mp hk).1]
      have ed : (∑ k ∈ univ.erase i, r' k * ‖y k‖^2) = D := by
        apply sum_congr rfl
        intro k hk
        rw [er k (mem_erase.mp hk).1]
      unfold Q
      rw [ea, ← add_sum_erase univ (fun k => r' k * ‖y k‖^2) (mem_univ i),ed,sub_add_eq_sub_sub]
    have eu (j : Point 3) : Q a y (Z (insert i S) (Function.update u i j))
        (R (insert i S) (Function.update u i j)) =
        ‖A + y i * z i j‖^2 - r i j * ‖y i‖^2 - D := by
      rw [part _ _ (fun k hk => by simp [Z,hk]) (fun k hk => by simp [R,hk])]
      simp [Z,R]
    simp_rw [eu]
    rw [part _ _ (fun _ _ => rfl) (fun _ _ => rfl)]
    simp only [Z,R,hiS,ite_false,expand]
    have dist (A B C D E x y z : ℝ) (j : Point 3) :
        p i j * (A + B*x + C*y + D*z - E) =
        p i j * A + B*(p i j*x) + C*(p i j*y) + D*(p i j*z) - p i j * E := by ring
    simp only [dist, sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,hp,hr,hi,hs,one_mul]

theorem real_eval (x h t : ℝ) :
    ∑ j, B t j * axisVal x h j = x+h*t := by
  rw [Fin.sum_univ_three]
  norm_num [B,axisVal]
  ring

theorem real_child (x h : ℝ) (c : Fin 2) (i : Fin 3) :
    ∑ j, row c i j * axisVal x h j = axisVal (x + h/2*c.val) (h/2) i := by
  rw [Fin.sum_univ_three]
  rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;>
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [row,axisVal] <;> ring

def P (x : ℂ) (h : ℝ) (j : Point 3) := x + ((h/2:ℝ):ℂ) * lattice j

theorem pair_real (u v : Fin 3 → ℝ) (hv : ∑ j, v j = 1) (x : ℂ) (h : ℝ) :
    (∑ j : Point 3, u j.1 * v j.2 * (P x h j).re) = ∑ j, u j * axisVal x.re h j := by
  simp only [P,lattice,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  simp_rw [mul_right_comm (u _) (v _)]
  simpa only [hv,mul_one,axisVal] using pair_sum (fun j => u j * axisVal x.re h j) v

theorem pair_im (u v : Fin 3 → ℝ) (hu : ∑ j, u j = 1) (x : ℂ) (h : ℝ) :
    (∑ j : Point 3, u j.1 * v j.2 * (P x h j).im) = ∑ j, v j * axisVal x.im h j := by
  simp only [P,lattice,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,mul_assoc (u _) (v _)]
  simpa only [hu,one_mul,axisVal] using pair_sum u (fun j => v j * axisVal x.im h j)

theorem pair_sq (x : ℂ) (h : ℝ) (j : Point 3) :
    ‖P x h j‖^2 - h^2/4*mids j = sqPair x h j := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [P,lattice,mids,sqPair,axisSq,axisVal,mid,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  ring

def coeff (a : ℂ) (y x : Fin (n+1) → ℂ) (h : ℝ) (u : Control n) :=
  Q a y (fun i => P (x i) h (u i)) (fun i => h^2/4*mids (u i))

def point (x : Fin (n+1) → ℂ) (h : ℝ) (t : Coord n) : Fin (n+1) → ℂ :=
  fun k => ⟨(x k).re + h*(t k).1, (x k).im + h*(t k).2⟩

theorem evaluate (a : ℂ) (y x : Fin (n+1) → ℂ) (h : ℝ) (t : Coord n) :
    mass (basis t) (coeff a y x h) = ‖affine a y (point x h t)‖^2 := by
  have hp (k) : ∑ j, pairB (t k) j = 1 := by
    unfold pairB
    rw [pair_sum,B_sum,B_sum,one_mul]
  change mass _ _ = _
  rw [show ‖affine a y (point x h t)‖^2 = Q a y (point x h t) (fun _ => 0) by simp [Q]]
  apply average (fun k => pairB (t k)) hp a y (fun k => P (x k) h) (fun _ j => h^2/4*mids j)
  · intro k
    unfold pairB
    rw [pair_real _ _ (B_sum _), real_eval]
    rfl
  · intro k
    unfold pairB
    rw [pair_im _ _ (B_sum _), real_eval]
    rfl
  · intro k
    unfold pairB
    simp_rw [pair_sq]
    rw [pair_marginal _ _ (B_sum _) (B_sum _),axis_eval,axis_eval,sub_zero,
      Complex.sq_norm,Complex.normSq_apply]
    simp [point,sq]

theorem subdivision (a : ℂ) (y x : Fin (n+1) → ℂ) (h : ℝ) (c : Child n) (i : Control n) :
    refineCoeff c (coeff a y x h) i = coeff a y (childBase x h c) (h/2) i := by
  have hp (k) : ∑ j, pairRow (c k) (i k) j = 1 := by
    unfold pairRow
    rw [pair_sum,row_sum,row_sum,one_mul]
  apply average (fun k => pairRow (c k) (i k)) hp a y (fun k => P (x k) h)
    (fun _ j => h^2/4*mids j) (fun k => P (childBase x h c k) (h/2) (i k))
    (fun k => (h/2)^2/4*mids (i k))
  · intro k
    unfold pairRow
    rw [pair_real _ _ (row_sum _ _),real_child]
    simp [P,childBase,lattice,axisVal]
  · intro k
    unfold pairRow
    rw [pair_im _ _ (row_sum _ _),real_child]
    simp [P,childBase,lattice,axisVal]
  · intro k
    unfold pairRow
    simp_rw [pair_sq]
    rw [pair_marginal _ _ (row_sum _ _) (row_sum _ _),axis_child,axis_child]
    simp [sqPair,childBase,lattice]

theorem parent_eq (a : ℂ) (y o : Fin (n+1) → ℂ) (h τ : ℝ) (b : Grid n N) (u : Control n) :
    parent a y o h τ b u = τ * coeff a y (node h o b) h u / chartDenom o h b u := by
  have e : node h (greville o h u) b = fun k => P (node h o b k) h (u k) := by
    funext k
    unfold node greville P
    ring
  unfold parent ctrl coeff Q chartDenom
  rw [e, mul_sum]
  simp_rw [mul_assoc]

theorem normalized_child (a : ℂ) (y o : Fin (n+1) → ℂ) {h : ℝ} (τ : ℝ) (b : Grid n N)
    (c : Child n) (i : Control n) (hh : 0 < h) (hs : h^2*((n:ℝ)+1) ≤ 1) (hb : box o h N) :
    (∑ j, chartRow o h (b,c,i) j * parent a y o h τ b j) =
      τ * coeff a y (childBase (node h o b) h c) (h/2) i /
        coeffD (childBase (node h o b) h c) (h/2) i := by
  have e : refineCoeff c (chartDenom o h b) = coeffD (childBase (node h o b) h c) (h/2) := by
    rw [show chartDenom o h b = coeffD (node h o b) h from funext (coeff_chart o h b)]
    exact funext (denom_child _ _ _)
  simp_rw [parent_eq, mul_div_assoc, mul_left_comm (chartRow o h (b,c,i) _) τ, ← mul_sum]
  rw [← e, ← subdivision]
  exact congrArg (τ * ·) (normalized_coeff c (chart_positive hh hs hb b)
    (coeff a y (node h o b) h) i)

theorem born_eval (a : ℂ) (y o : Fin (n+1) → ℂ) {h : ℝ} (τ : ℝ) (b : Grid n N)
    (t : Coord n) (hh : 0 < h) (hs : h^2*((n:ℝ)+1) ≤ 1) (hb : box o h N) :
    (∑ j, law (basis t) (chartDenom o h b) j * parent a y o h τ b j) =
      τ * ‖affine a y (point (node h o b) h t)‖^2 /
        (1 + ∑ k, ‖point (node h o b) h t k‖^2) := by
  have e (j) : law (basis t) (chartDenom o h b) j * parent a y o h τ b j =
      τ * (basis t j * coeff a y (node h o b) h j) / mass (basis t) (chartDenom o h b) := by
    have hj := chart_positive hh hs hb b j
    rw [parent_eq, law]
    field_simp
  simp_rw [e, ← sum_div, ← mul_sum]
  change τ * mass (basis t) (coeff a y (node h o b) h) / _ = _
  rw [evaluate, show chartDenom o h b = coeffD (node h o b) h from funext (coeff_chart o h b),
    denom_eval]
  simp only [Complex.sq_norm,Complex.normSq_apply]
  simp [point,sq]
end PaperOne.Numerator
end
end

section
-- Hilbert
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
noncomputable section
namespace PaperOne.Hilbert
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
/-- The real L² norm on the bundled Lp space. -/
theorem sq_integral (f : Lp ℝ 2 μ) : ‖f‖^2 = ∫ a, f a * f a ∂μ := by
  have ht : (2:ENNReal).toReal = 2 := by simp
  rw [Lp.norm_def, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f), eLpNorm', ht, ← ENNReal.toReal_rpow,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt ENNReal.toReal_nonneg,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun a => mul_self_nonneg (f a))
      ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable f))]
  congr 1
  apply lintegral_congr
  intro a
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by simp, ENNReal.rpow_natCast, ← sq,
    ← sq_abs, ← Real.norm_eq_abs, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [ofReal_norm]

scoped instance innerReal : Inner ℝ (Lp ℝ 2 μ) :=
  ⟨fun f g => ∫ a, f a * g a ∂μ⟩

scoped instance ipReal : InnerProductSpace ℝ (Lp ℝ 2 μ) where
  norm_sq_eq_re_inner f := sq_integral f
  conj_inner_symm f g := by
    change (∫ a, g a * f a ∂μ) = ∫ a, f a * g a ∂μ
    simp_rw [mul_comm (g _) (f _)]
  add_left f g h := by
    change (∫ a, (f+g) a * h a ∂μ) = (∫ a, f a * h a ∂μ) + ∫ a, g a * h a ∂μ
    rw [← integral_add (f := fun a => f a * h a) (g := fun a => g a * h a) ((Lp.memLp f).integrable_mul (Lp.memLp h))
      ((Lp.memLp g).integrable_mul (Lp.memLp h))]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with a ha
    rw [ha, Pi.add_apply, add_mul]
  smul_left f g c := by
    change (∫ a, (c • f) a * g a ∂μ) = c * ∫ a, f a * g a ∂μ
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with a ha
    simp [ha, mul_assoc]

open scoped PaperOne.Frame
variable {d : ℕ} (hd : 4 ≤ d)
abbrev H := Lp ℝ 2 (Frame.sphereLaw hd)
abbrev S (k : ℕ) := Lp ℝ 2 (Frame.law k)

scoped instance prob : IsProbabilityMeasure (Frame.sphereLaw hd) :=
  ⟨by unfold Frame.sphereLaw; rw [Measure.map_apply (Frame.xm hd) MeasurableSet.univ, preimage_univ, measure_univ]⟩

def rep (v : H hd) : Pure d → ℝ := v
theorem measurable (v : H hd) : Measurable (rep hd v) := (Lp.stronglyMeasurable v).measurable

theorem lift (A : Pure d → ℝ) (hA : Measurable A) (ha : ∀ a, A a ∈ Icc (0:ℝ) 1) :
    ∃ v : H hd, rep hd v =ᵐ[(Frame.law d).map (Frame.x hd)] A := by
  have h : MemLp A 2 (Frame.sphereLaw hd) :=
    MemLp.of_bound hA.aestronglyMeasurable 1 (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ha a).1]; exact (ha a).2)
  exact ⟨h.toLp A,h.coeFn_toLp⟩

theorem norm_eq (v : H hd) :
    ‖v‖^2 = ∫ g, (rep hd v (Frame.x hd g))^2 ∂Frame.law d := by
  rw [sq_integral]
  change (∫ a, rep hd v a * rep hd v a ∂(Frame.law d).map (Frame.x hd)) = _
  rw [integral_map (f := fun a => rep hd v a * rep hd v a) (Frame.xm hd).aemeasurable
    ((measurable hd v).mul (measurable hd v)).aestronglyMeasurable]
  simp [sq]
def X : H hd →ₗᵢ[ℝ] S d :=
  Lp.compMeasurePreservingₗᵢ ℝ (Frame.x hd) ⟨Frame.xm hd,rfl⟩

def Y {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : H hd →ₗᵢ[ℝ] S d :=
  Lp.compMeasurePreservingₗᵢ ℝ (Frame.y hd r hr) ⟨Frame.ym hd r hr,Frame.marginal hd r hr⟩

def operator {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : H hd →L[ℝ] H hd :=
  (ContinuousLinearMap.adjoint (X hd).toContinuousLinearMap).comp (Y hd hr).toContinuousLinearMap

theorem pairing {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (v w : H hd) :
    ⟪v,operator hd hr w⟫ = ∫ g, rep hd v (Frame.x hd g) *
      rep hd w (Frame.y hd r hr g) ∂Frame.law d := by
  rw [operator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  change (∫ g, X hd v g * Y hd hr w g ∂Frame.law d) = _
  have hx : MeasurePreserving (Frame.x hd) (Frame.law d) (Frame.sphereLaw hd) :=
    ⟨Frame.xm hd, rfl⟩
  have hy : MeasurePreserving (Frame.y hd r hr) (Frame.law d) (Frame.sphereLaw hd) :=
    ⟨Frame.ym hd _ _,Frame.marginal hd _ _⟩
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving v hx, Lp.coeFn_compMeasurePreserving w hy]
    with g h1 h2
  exact congrArg₂ (fun a b : ℝ => a*b) h1 h2

theorem contract {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (v : H hd) :
    ‖operator hd hr v‖ ≤ ‖v‖ := by
  rw [operator, ContinuousLinearMap.comp_apply]
  apply le_trans (ContinuousLinearMap.le_opNorm _ _)
  rw [ContinuousLinearMap.adjoint.norm_map]
  have h := (X hd).norm_toContinuousLinearMap_le
  change ‖(X hd).toContinuousLinearMap‖ * ‖Y hd hr v‖ ≤ ‖v‖
  rw [(Y hd hr).norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) h

theorem symmetric {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (v w : H hd) :
    ⟪operator hd hr v,w⟫ = ⟪v,operator hd hr w⟫ := by
  rw [real_inner_comm,pairing,pairing,Frame.symmetric hd r hr (measurable hd w) (measurable hd v)]
open Harmonics

def T (n : ℕ) : H hd →L[ℝ] H hd := operator hd (Frame.t_mem n)

theorem concrete_expansion {U : Type*} (p : ℕ → U → H hd)
    (moment : ∀ n k u, T hd n (p k u) =
      ∑ i ∈ Finset.range (k+1), weight d k i (Frame.t n) • mixed p u i (k-i))
    (approx : ∀ n v, T hd n v ∈ closure (⋃ k, (levels p k : Set (H hd))))
    (locality : ∀ v w, (∀ᵐ z ∂Frame.sphereLaw hd, rep hd v z ∈ Set.Icc (0:ℝ) 1) →
      (∀ᵐ z ∂Frame.sphereLaw hd, rep hd w z ∈ Set.Icc (0:ℝ) 1) →
      ⟪v,T hd 0 w⟫ = 0 → Radial.localMoments d (coeff (levels p) v w)) :
    Frame.Expansion hd :=
  frame_expansion p hd (T hd) (rep hd) (measurable hd) (norm_eq hd) (lift hd)
    (fun n => pairing hd (Frame.t_mem n)) moment approx locality
theorem pair_integrable {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (v w : H hd) :
    Integrable (fun p => rep hd v p.1 * rep hd w p.2) (Frame.pairLaw hd _ hr) := by
  have ha : Measurable (fun p : Pure d × Pure d => rep hd v p.1 * rep hd w p.2) := ((measurable hd v).comp measurable_fst).mul ((measurable hd w).comp measurable_snd)
  rw [Frame.pairLaw, integrable_map_measure ha.aestronglyMeasurable
    ((Frame.xm hd).prodMk (Frame.ym hd _ hr)).aemeasurable]
  have hx : MeasurePreserving (Frame.x hd) (Frame.law d) (Frame.sphereLaw hd) :=
    ⟨Frame.xm hd, rfl⟩
  have hy : MeasurePreserving (Frame.y hd r hr) (Frame.law d) (Frame.sphereLaw hd) :=
    ⟨Frame.ym hd _ _,Frame.marginal hd _ _⟩
  exact ((Lp.memLp v).comp_measurePreserving hx).integrable_mul
    ((Lp.memLp w).comp_measurePreserving hy)

theorem correlation {U : Type*} (p : ℕ → U → H hd)
    (moment : ∀ r (hr : r ∈ Icc (0:ℝ) 1) k u, operator hd hr (p k u) =
      ∑ i ∈ Finset.range (k+1), weight d k i r • mixed p u i (k-i))
    (approx : ∀ r (hr : r ∈ Icc (0:ℝ) 1) v, operator hd hr v ∈
      closure (⋃ k, (levels p k : Set (H hd))))
    (v w : H hd) (fixed : operator hd (right_mem_Icc.mpr zero_le_one) w = w) :
    Radial.Correlation hd (rep hd v) (rep hd w) (coeff (levels p) v w) := by
  have h (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :=
    all_overlaps p hd v w (operator hd hr) r (symmetric hd hr) (contract hd hr)
      (moment r hr) (approx r hr v)
  constructor
  · refine ⟨(Lp.memLp v).integrable_mul (Lp.memLp w), ?_⟩
    have ht := h 1 (right_mem_Icc.mpr zero_le_one)
    simp only [Radial.at_one hd, mul_one, fixed] at ht
    exact ht
  · intro r hr
    refine ⟨pair_integrable hd hr v w, ?_⟩
    have ht := h r hr
    rw [pairing] at ht
    have ha := ((measurable hd v).comp measurable_fst).mul ((measurable hd w).comp measurable_snd)
    rw [Frame.pairLaw, integral_map (f := fun p => rep hd v p.1 * rep hd w p.2)
      ((Frame.xm hd).prodMk (Frame.ym hd _ hr)).aemeasurable ha.aestronglyMeasurable]
    exact ht

theorem born_mem (u z : Pure d) : born u z ∈ Icc (0:ℝ) 1 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) u.val z.val
  rw [u.property, z.property, one_mul] at h
  exact ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) h⟩

theorem probe_exists (n : ℕ) (u : Pure d) :
    ∃ v : H hd, rep hd v =ᵐ[Frame.sphereLaw hd] (fun z => born u z ^ n) := by
  apply lift hd
  · unfold born
    exact (((continuous_const.inner continuous_subtype_val).norm.pow 2).pow n).measurable
  · intro a
    exact ⟨pow_nonneg (born_mem u a).1 _,pow_le_one₀ (born_mem u a).1 (born_mem u a).2⟩

def probe (n : ℕ) (u : Pure d) : H hd := (probe_exists hd n u).choose

theorem probe_eq (n : ℕ) (u : Pure d) :
    rep hd (probe hd n u) =ᵐ[Frame.sphereLaw hd] (fun z => born u z ^ n) :=
  (probe_exists hd n u).choose_spec

theorem mixed_eq (i j : ℕ) (u : Pure d) :
    rep hd (mixed (probe hd) u i j) =ᵐ[Frame.sphereLaw hd]
      (fun z => born u z ^ i * (1-born u z)^j) := by
  induction j generalizing i with
  | zero => simpa [mixed] using probe_eq hd i u
  | succ j ih =>
    rw [mixed]
    filter_upwards [Lp.coeFn_sub (mixed (probe hd) u i j) (mixed (probe hd) u (i+1) j),
      ih i,ih (i+1)] with z h h1 h2
    change rep hd (mixed (probe hd) u i j - mixed (probe hd) u (i+1) j) z =
      rep hd (mixed (probe hd) u i j) z - rep hd (mixed (probe hd) u (i+1) j) z at h
    rw [h,h1,h2]
    ring
end PaperOne.Hilbert
end
end

section
-- Probe
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace PaperOne.Frame
noncomputable section
namespace PaperOne.Probe
open PaperOne.Frame
attribute [local instance] PaperOne.Frame.instCompact
variable {d : ℕ} (i j k : Fin d)

def X (g : U d) := g.val i j
theorem xc : Continuous (X i j) := continuous_subtype_val.matrix_elem i j

theorem avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : U d → E) (hf : Continuous f) (h : U d) :
    (∫ g, f (g*h) ∂haar d) = ∫ g, f g ∂haar d := by
  have e := integral_map (μ := haar d) (haar_right h).measurable.aemeasurable hf.measurable.aestronglyMeasurable
  rwa [(haar_right h).map_eq, eq_comm] at e

theorem rotate_cols (hjk : j ≠ k) (q : ℂ) (hq : ‖q‖ = 1) :
    ∃ h : U d, ∀ g : U d, X i j (g*h) = X i j g ∧ X i k (g*h) = q * X i k g := by
  let v : Pure d := ⟨col 1 j,col_norm _ _⟩
  let w : Pure d := ⟨col 1 k,col_norm _ _⟩
  obtain ⟨h,h1,h2⟩ := realize_two v (rotate q hq w) j k hjk (by
    change ⟪col 1 j,q • col 1 k⟫_ℂ = 0
    rw [inner_smul_right,col_inner,ite_eq_right hjk,mul_zero])
  have hj (a : Fin d) : h.val a j = if a=j then 1 else 0 := by
    change col h j a = _
    rw [h1]
    exact Matrix.one_apply
  have hk (a : Fin d) : h.val a k = q * (if a=k then 1 else 0) := by
    change col h k a = _
    rw [h2]
    change q * (1 : Matrix (Fin d) (Fin d) ℂ) a k = _
    rw [Matrix.one_apply]
  refine ⟨h, fun g => ?_⟩
  change (g.val*h.val) i j = g.val i j ∧ (g.val*h.val) i k = q * g.val i k
  simp [Matrix.mul_apply,hj,hk,mul_ite,mul_comm]

theorem iso (hjk : j ≠ k) {z : ℝ} (hz : 0 ≤ z) :
    ∃ h : U d, ∀ g : U d, X i j g + (Real.sqrt z:ℂ)*X i k g =
      (Real.sqrt (1+z):ℂ) * X i j (g*h) := by
  let a := (Real.sqrt (1+z):ℂ)
  let b := (Real.sqrt z:ℂ)
  have ha : a ≠ 0 := by unfold a; exact_mod_cast (by positivity : Real.sqrt (1+z) ≠ 0)
  have hn : ‖col 1 j + b • col 1 k‖ = Real.sqrt (1+z) := by
    have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (col 1 j) (b • col 1 k)
      (by rw [inner_smul_right,col_inner,ite_eq_right hjk,mul_zero])
    simp only [norm_smul,col_norm,b,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),mul_one,Real.mul_self_sqrt hz] at e
    rw [← Real.sqrt_sq (norm_nonneg _),sq,e]
  let v : Pure d := ⟨a⁻¹ • (col 1 j + b • col 1 k), by
    rw [norm_smul,hn,norm_inv]
    simp only [a,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_mul_cancel₀ (by positivity)⟩
  obtain ⟨h,he⟩ := realize v j
  have hj (l : Fin d) : a * h.val l j = (if l=j then 1 else 0) + b*(if l=k then 1 else 0) := by
    change a * col h j l = _
    rw [he]
    change a * (a⁻¹ * ((1 : Matrix (Fin d) (Fin d) ℂ) l j + b* (1 : Matrix (Fin d) (Fin d) ℂ) l k)) = _
    rw [mul_inv_cancel_left₀ ha, Matrix.one_apply, Matrix.one_apply]
  refine ⟨h, fun g => ?_⟩
  change g.val i j + b*g.val i k = a * (g.val*h.val) i j
  rw [Matrix.mul_apply,Finset.mul_sum]
  simp_rw [mul_left_comm a (g.val i _),hj]
  simp_rw [mul_add, Finset.sum_add_distrib]
  simp [mul_comm]


def R (n : ℕ) := ∫ g, (‖X i j g‖^2)^n ∂haar d
def m (n a : ℕ) := ∫ g, (‖X i j g‖^2)^(n-a) * (‖X i k g‖^2)^a ∂haar d

open Finset
theorem integral_iso (hjk : j ≠ k) (n : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    (1+z)^n * R i j n =
    ∑ a ∈ range (n+1), z^a * ((n.choose a:ℝ)^2 * m i j k n a) := by
  let b := (Real.sqrt z:ℂ)
  let A := X i j
  let B := X i k
  have ca : Continuous A := xc _ _
  have cb : Continuous B := xc _ _
  let C := fun (a : ℕ) (g : U d) => (b * B g)^a * (A g)^(n-a) * (n.choose a:ℂ)
  have cc (a : ℕ) : Continuous (C a) := by unfold C; fun_prop
  have he (w : ℂ) : w * star w = ((‖w‖^2:ℝ):ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hb : ‖b‖^2 = z := by simp [b,Real.sq_sqrt hz]
  have off (a r : ℕ) (h : r ≠ a) :
      (∫ g, C a g * star (C r g) ∂haar d) = 0 := by
    obtain ⟨q,hq,hq'⟩ := Harmonics.separating_phase h.symm
    obtain ⟨u,hu⟩ := rotate_cols i j k hjk q hq
    have eq := avg (fun g => C a g * star (C r g)) ((cc a).mul (cc r).star) u
    have ht (g : U d) (l : ℕ) : C l (g*u) = q^l * C l g := by
      unfold C A B
      rw [(hu g).1,(hu g).2,mul_left_comm b q,mul_pow]
      ring
    have eg (g : U d) : C a (g*u) * star (C r (g*u)) = -(C a g * star (C r g)) := by
      rw [ht,ht,star_mul,star_pow]
      linear_combination C a g * star (C r g) * hq'
    simp_rw [eg,integral_neg] at eq
    linear_combination (-1/2 : ℂ) * eq
  obtain ⟨u,hu⟩ := iso i j k hjk hz
  have h1 : (1+z)^n * R i j n = ∫ g, (‖b * B g + A g‖^2)^n ∂haar d := by
    unfold R
    rw [← avg (fun g => (‖X i j g‖^2)^n) (((xc i j).norm.pow 2).pow n) u,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with g
    unfold A B b
    rw [add_comm _ (X i j g),hu g,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,Real.sq_sqrt (by positivity : 0 ≤ 1+z),mul_pow]
  have h2 (g : U d) : (((‖b * B g + A g‖^2)^n:ℝ) : ℂ) =
      ∑ a ∈ range (n+1), ∑ r ∈ range (n+1), C a g * star (C r g) := by
    rw [Complex.ofReal_pow,← he,mul_pow,← star_pow,add_pow,star_sum,sum_mul]
    simp only [C,mul_sum]
  have hint (a r : ℕ) : Integrable (fun g => C a g * star (C r g)) (haar d) :=
    ((cc a).mul (cc r).star).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply Complex.ofReal_injective
  rw [h1,← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [h2]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun r _ => hint a r))]
  apply sum_congr rfl
  intro a ha
  rw [integral_finsetSum _ (fun r _ => hint a r),sum_eq_single_of_mem a ha (fun r _ h => off a r h)]
  unfold m
  rw [← integral_const_mul,← integral_const_mul,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with g
  rw [he]
  congr 1
  unfold C A B
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  rw [mul_pow _ _ 2,mul_pow _ _ 2,← pow_mul,← pow_mul,
    Nat.mul_comm a 2,Nat.mul_comm (n-a) 2,pow_mul,pow_mul,mul_pow,hb]
  ring


theorem mass (g : U d) : (∑ l : Fin d, ‖X i l g‖^2) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  have h := congrArg (fun a => a i i) g.property.2
  simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,X] using h

theorem same (hjk : j ≠ k) {l : Fin d} (hjl : j ≠ l) (n : ℕ) :
    m i j l (n+1) 1 = m i j k (n+1) 1 := by
  obtain ⟨h,h1,h2⟩ := realize_two ⟨col 1 j,col_norm _ _⟩ ⟨col 1 l,col_norm _ _⟩ j k hjk
    (by change ⟪col 1 j, col 1 l⟫_ℂ = 0; rw [col_inner,ite_eq_right hjl])
  have hj (a : Fin d) : h.val a j = if a=j then 1 else 0 := by
    change col h j a = _
    rw [h1]
    exact Matrix.one_apply
  have hk (a : Fin d) : h.val a k = if a=l then 1 else 0 := by
    change col h k a = _
    rw [h2]
    exact Matrix.one_apply
  unfold m
  rw [← avg (fun g => (‖X i j g‖^2)^(n+1-1) * (‖X i k g‖^2)^1) ((((xc i j).norm.pow 2).pow (n+1-1)).mul (((xc i k).norm.pow 2).pow 1)) h]
  apply integral_congr_ae
  filter_upwards with g
  have hg : X i j (g*h) = X i j g ∧ X i k (g*h) = X i l g := by
    change (g.val*h.val) i j = g.val i j ∧ (g.val*h.val) i k = g.val i l
    simp [Matrix.mul_apply,hj,hk]
  rw [hg.1,hg.2]

theorem conserved (hjk : j ≠ k) (n : ℕ) :
    R i j n - R i j (n+1) = ((d:ℝ)-1)*m i j k (n+1) 1 := by
  have e : (∑ l : Fin d, m i j l (n+1) 1) = R i j n := by
    unfold m R
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards with g
      simp only [Nat.add_sub_cancel,pow_one,← Finset.mul_sum,mass,mul_one]
    · intro l _
      exact ((((xc i j).norm.pow 2).pow (n+1-1)).mul (((xc i l).norm.pow 2).pow 1)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have eq : m i j j (n+1) 1 = R i j (n+1) := by
    unfold m R
    simp only [Nat.add_sub_cancel,pow_one,pow_succ _ n]
  rw [← e,← sum_erase_add _ _ (Finset.mem_univ j),eq,add_sub_cancel_right]
  rw [Finset.sum_congr rfl (fun l h => same i j k hjk (Finset.ne_of_mem_erase h).symm n),
    Finset.sum_const, nsmul_eq_mul, card_erase_of_mem (Finset.mem_univ j), card_univ,Fintype.card_fin]
  have hd : 1 ≤ d := by have := i.isLt; omega
  rw [Nat.cast_sub hd,Nat.cast_one]

/-- Every coordinate of a Haar unitary has the exact required moments. -/
theorem haar_moment (hd : 3 ≤ d) (n : ℕ) :
    R i j n = 1 / ((n+(d-1)).choose (d-1):ℝ) := by
  have hk : ∃ k : Fin d, j ≠ k := by
    by_cases h : j = ⟨0, by omega⟩
    · exact ⟨⟨1,by omega⟩,by simp [h]⟩
    · exact ⟨_,h⟩
  obtain ⟨l,hl⟩ := hk
  have h : d+1-2 = d-1 := by omega
  rw [← h]
  apply Harmonics.sphere_moment (by omega : 4 ≤ d+1)
  · simp [R]
  · intro a
    refine ⟨m i j l (a+1),?_,integral_iso i j l hl (a+1)⟩
    rw [conserved i j l hl, Nat.cast_add,Nat.cast_one]
    ring


theorem scaled_law (hd : 3 ≤ d) (b q : ℂ) (hq : ‖q‖ = 1) :
    (haar d).map (fun g => q * (b * X i j g)) = (haar d).map (fun g => b * X i j g) := by
  have h : ∃ k : Fin d, k ≠ j := by
    by_cases e : j = ⟨0, by omega⟩
    · exact ⟨⟨1,by omega⟩,by simp [e]⟩
    · exact ⟨_,Ne.symm e⟩
  obtain ⟨l,hl⟩ := h
  obtain ⟨u,hu⟩ := rotate_cols i l j hl q hq
  have e : (fun g => q * (b * X i j g)) =
      (fun g => b * X i j g) ∘ (fun g => g*u) := by
    funext g
    simp only [Function.comp_apply,(hu g).2,mul_left_comm]
  rw [e,← Measure.map_map ((xc i j).measurable.const_mul b) (haar_right u).measurable,
    (haar_right u).map_eq]

/-- Exact scalar conditional expectation, with d perpendicular directions
and ambient dimension d+1. No moment assumptions remain. -/
theorem haar_tilt (hd : 3 ≤ d) (n : ℕ) (c b : ℂ) (s t : ℝ)
    (hc : ‖c‖^2 = t*s) (hb : ‖b‖^2 = (1-t)*(1-s)) :
    (∫ g, (‖c + b * X i j g‖^2)^n ∂haar d) =
      ∑ a ∈ range (n+1), Harmonics.weight (d+1) n a t * s^a * (1-s)^(n-a) := by
  have he : Continuous (fun g => b*X i j g) := continuous_const.mul (xc i j)
  apply Harmonics.circle_moment _ _ _ _ _ _ _ hc he.measurable (scaled_law i j hd b)
  · intro a r
    exact ((he.pow a).mul (he.star.pow r)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro a
    simp_rw [norm_mul, mul_pow, hb, integral_const_mul]
    change ((1-t)*(1-s))^a * R i j a = _
    rw [haar_moment i j hd,show d+1-2 = d-1 by omega]
    simp only [mul_pow]
    ring

theorem as_coord (u : Pure d) :
    ∃ h : U d, ∀ g : U d, ⟪u.val,col g j⟫_ℂ = X i j (h*g) := by
  obtain ⟨a,ha⟩ := realize u i
  refine ⟨a⁻¹, fun g => ?_⟩
  rw [← ha]
  change ⟪col a i,col g j⟫_ℂ = (star a.val * g.val) i j
  simp [PiLp.inner_apply, col,Matrix.mul_apply, Matrix.star_eq_conjTranspose,mul_comm]

theorem haar_probe (hd : 3 ≤ d) (n : ℕ) (c b : ℂ) (s t : ℝ)
    (hc : ‖c‖^2 = t*s) (hb : ‖b‖^2 = (1-t)*(1-s)) (u : Pure d) :
    (∫ g, (‖c + b * ⟪u.val,col g j⟫_ℂ‖^2)^n ∂haar d) =
      ∑ a ∈ range (n+1), Harmonics.weight (d+1) n a t * s^a * (1-s)^(n-a) := by
  obtain ⟨h,hh⟩ := as_coord j j u
  simp_rw [hh]
  rw [← haar_tilt j j hd n c b s t hc hb]
  have hm : Measurable (fun g => (‖c+b*X j j g‖^2)^n) :=
    ((((xc j j).measurable.const_mul b).const_add c).norm.pow_const 2).pow_const n
  have e := integral_map (μ := haar d) (haar_left h).measurable.aemeasurable hm.aestronglyMeasurable
  rwa [(haar_left h).map_eq,eq_comm] at e


theorem direction (v : Vec d) (l : Fin d) :
    ∃ w : Pure d, v = (‖v‖:ℂ) • w.val := by
  by_cases h : v = 0
  · exact ⟨⟨col 1 l,col_norm _ _⟩, by simp [h]⟩
  have hne := (norm_pos_iff.mpr h).ne'
  refine ⟨⟨(‖v‖:ℂ)⁻¹ • v, ?_⟩, ?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hne]
  · exact (smul_inv_smul₀ (by exact_mod_cast hne : (‖v‖:ℂ) ≠ 0) v).symm

def rest (g : U (d+1)) (v : Pure (d+1)) : Vec d :=
  WithLp.toLp 2 (fun a : Fin d => ⟪col g a.succ,v.val⟫_ℂ)
def first (g : U (d+1)) : Pure (d+1) := ⟨col g 0,col_norm _ _⟩
theorem rest_sq (g : U (d+1)) (v : Pure (d+1)) :
    ‖rest g v‖^2 = 1 - born v (first g) := by
  obtain ⟨a,ha⟩ := realize v 0
  have e (l : Fin (d+1)) : ‖⟪col g l,v.val⟫_ℂ‖ = ‖X 0 l (a⁻¹*g)‖ := by
    rw [norm_inner_symm,← ha]
    change ‖⟪col a 0,col g l⟫_ℂ‖ = ‖(star a.val * g.val) 0 l‖
    simp [PiLp.inner_apply,col,Matrix.mul_apply,Matrix.star_eq_conjTranspose,mul_comm]
  have hm := mass 0 (a⁻¹*g)
  simp_rw [← e] at hm
  rw [Fin.sum_univ_succ] at hm
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ l : Fin d, ‖⟪col g l.succ,v.val⟫_ℂ‖^2) = 1 - ‖⟪v.val,col g 0⟫_ℂ‖^2
  rw [norm_inner_symm v.val]
  linarith

def perpendicular (g : U (d+1)) (h : U d) (l : Fin d) : Vec (d+1) :=
  ∑ a : Fin d, h.val a l • col g a.succ

theorem perp_pair (g : U (d+1)) (h : U d) (l : Fin d) (v : Pure (d+1)) :
    ⟪v.val,perpendicular g h l⟫_ℂ = ⟪rest g v,col h l⟫_ℂ := by
  unfold perpendicular
  rw [inner_sum,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [inner_smul_right]
  change h.val a l * ⟪v.val,col g a.succ⟫_ℂ =
    ⟪⟪col g a.succ,v.val⟫_ℂ,h.val a l⟫_ℂ
  rw [RCLike.inner_apply,inner_conj_symm]

/-- Fixed-frame probe formula with arbitrary unit vector v. Haar averaging
is over the entire complement of the frame's first axis. -/
theorem complement_probe (hd : 3 ≤ d) (g : U (d+1)) (v : Pure (d+1))
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∫ h, (‖⟪v.val,(Real.sqrt t : ℂ) • col g 0 +
      (Real.sqrt (1-t) : ℂ) • perpendicular g h j⟫_ℂ‖^2)^n ∂haar d) =
    ∑ a ∈ range (n+1), Harmonics.weight (d+1) n a t *
      born v (first g)^a * (1-born v (first g))^(n-a) := by
  obtain ⟨w,hw⟩ := direction (rest g v) j
  let c := (Real.sqrt t:ℂ)*⟪v.val,col g 0⟫_ℂ
  let b := (Real.sqrt (1-t):ℂ)*(‖rest g v‖:ℂ)
  have hc : ‖c‖^2 = t*born v (first g) := by
    unfold c
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht.1]
    rfl
  have hb : ‖b‖^2 = (1-t)*(1-born v (first g)) := by
    unfold b
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (sub_nonneg.mpr ht.2), Complex.norm_real,Real.norm_eq_abs,sq_abs,rest_sq]
  rw [← haar_probe j hd n c b _ _ hc hb w]
  apply integral_congr_ae
  filter_upwards with h
  rw [inner_add_right,inner_smul_right,inner_smul_right,perp_pair,hw,inner_smul_left]
  unfold c b
  simp only [Complex.conj_ofReal,mul_assoc]

theorem perp_entry (h : U d) (a : Fin d) :
    perpendicular 1 h j a.succ = h.val a j := by
  simp [perpendicular, col, Finset.sum_apply, Matrix.one_apply]

theorem perp_zero (h : U d) : perpendicular 1 h j 0 = 0 := by
  simp [perpendicular, col, Finset.sum_apply, Matrix.one_apply, (Fin.succ_ne_zero _).symm]

theorem change_basis (h : U d) :
    ∃ u : U (d+1), ∀ g : U (d+1), col (g*u) 0 = col g 0 ∧
      col (g*u) j.succ = perpendicular g h j := by
  have hn : ‖perpendicular 1 h j‖ = 1 := by
    have he := EuclideanSpace.norm_sq_eq (perpendicular 1 h j)
    rw [Fin.sum_univ_succ,perp_zero] at he
    simp_rw [perp_entry] at he
    have hc := EuclideanSpace.norm_sq_eq (col h j)
    rw [col_norm] at hc
    change (1:ℝ)^2 = ∑ a, ‖h.val a j‖^2 at hc
    rw [← hc,norm_zero] at he
    nlinarith [norm_nonneg (perpendicular 1 h j)]
  have ho : ⟪col 1 0,perpendicular 1 h j⟫_ℂ = 0 := by
    unfold perpendicular
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [inner_smul_right,col_inner,ite_eq_right (Fin.succ_ne_zero a).symm,mul_zero]
  obtain ⟨u,hu,hu'⟩ := realize_two (first 1) ⟨_,hn⟩ 0 j.succ (Fin.succ_ne_zero j).symm ho
  have h0 (l : Fin (d+1)) : u.val l 0 = if l=0 then 1 else 0 := by
    change col u 0 l = _
    rw [hu]
    exact Matrix.one_apply
  have hs (l : Fin (d+1)) : u.val l j.succ = perpendicular 1 h j l := by
    change col u j.succ l = _
    rw [hu']
  refine ⟨u,fun g => ⟨?_,?_⟩⟩
  · ext a
    change (g.val*u.val) a 0 = g.val a 0
    simp [Matrix.mul_apply,h0]
  · ext a
    change (g.val*u.val) a j.succ = _
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    simp only [hs,perp_zero,perp_entry,mul_zero,zero_add]
    simp [perpendicular, col, mul_comm]

def test (v : Pure (d+1)) (n : ℕ) (t : ℝ) (A : Pure (d+1) → ℝ)
    (g : U (d+1)) (h : U d) :=
  A (first g) * (‖⟪v.val,(Real.sqrt t : ℂ) • col g 0 +
      (Real.sqrt (1-t) : ℂ) • perpendicular g h j⟫_ℂ‖^2)^n

theorem weak_probe (hd : 3 ≤ d) (v : Pure (d+1)) (n : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (A : Pure (d+1) → ℝ)
    (hi : Integrable (Function.uncurry (test j v n t A)) ((haar (d+1)).prod (haar d)))
    (hm : Measurable (fun g : U (d+1) => A (first g) *
      (‖⟪v.val,(Real.sqrt t : ℂ) • col g 0 +
        (Real.sqrt (1-t) : ℂ) • col g j.succ⟫_ℂ‖^2)^n)) :
    (∫ g, A (first g) * (‖⟪v.val,(Real.sqrt t : ℂ) • col g 0 +
        (Real.sqrt (1-t) : ℂ) • col g j.succ⟫_ℂ‖^2)^n ∂haar (d+1)) =
    ∫ g, A (first g) * ∑ a ∈ range (n+1), Harmonics.weight (d+1) n a t *
      born v (first g)^a * (1-born v (first g))^(n-a) ∂haar (d+1) := by
  have e := integral_integral_swap hi
  refine Eq.trans ?_ (e.symm.trans ?_)
  · have h (u : U d) : (∫ g, test j v n t A g u ∂haar (d+1)) =
        ∫ g, A (first g) * (‖⟪v.val,(Real.sqrt t : ℂ) • col g 0 +
          (Real.sqrt (1-t) : ℂ) • col g j.succ⟫_ℂ‖^2)^n ∂haar (d+1) := by
      obtain ⟨b,hb⟩ := change_basis j u
      have he := integral_map (μ := haar (d+1)) (haar_right b).measurable.aemeasurable hm.aestronglyMeasurable
      rw [(haar_right b).map_eq] at he
      rw [he]
      apply integral_congr_ae
      filter_upwards with g
      have hf : first (g*b) = first g := Subtype.ext (hb g).1
      rw [hf,(hb g).1,(hb g).2]
      rfl
    simp_rw [h]
    simp
  · apply integral_congr_ae
    filter_upwards with g
    unfold test
    rw [integral_const_mul,complement_probe j hd g v n ht]
end PaperOne.Probe
end
end

section
-- ChartStep
open MeasureTheory Finset
noncomputable section
namespace PaperOne.ChartStep
open Charts Tensor POVM

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {n N : ℕ} {O X : Type} [Fintype O] [MeasurableSpace X]

structure Mesh (n N : ℕ) where
  o : Fin (n+1) → ℂ
  h : ℝ
  G : ℝ
  hh : 0 < h
  hs : h^2*((n:ℝ)+1) ≤ 1
  hg : 512*((n:ℝ)+1)^2 ≤ G
  small : h*((n:ℝ)+1) ≤ 1/128
  tube : width n G*h ≤ 1/2
  hb : box o h N

abbrev Outcome (n : ℕ) (O : Type) := O × Fin (n+2)
abbrev Test (n : ℕ) (O : Type) [Fintype O] := Measurement (n+2) O
def tau (E : Test n O) (a : Outcome n O) := weight (E.val a.1) a.2
def dir (z : Pure (n+2)) (E : Test n O) (a : Outcome n O) := state z (E.val a.1) a.2
def baseProb (E : Test n O) (a : Outcome n O) := tau E a / (2*(n+2:ℝ))
def inc (m : Mesh n N) (z : Pure (n+2)) (E : Test n O) (a : Outcome n O) :=
  increment (first (dir z E a)) (rest (dir z E a)) m.o m.h (tau E a) m.G (chartRow m.o m.h (N := N))

theorem tau_meas (z : Pure (n+2)) (a : Outcome n O) :
    Measurable (fun E : Test n O => tau E a) :=
  (measurable_data z a.2).1.comp
    (show Measurable (fun E : Test n O => E.val a.1) from (measurable_pi_apply a.1).comp measurable_subtype_coe)

theorem dir_meas (z : Pure (n+2)) (a : Outcome n O) :
    Measurable (fun E : Test n O => dir z E a) :=
  (measurable_data z a.2).2.comp
    (show Measurable (fun E : Test n O => E.val a.1) from (measurable_pi_apply a.1).comp measurable_subtype_coe)

theorem base_sum (E : Test n O) : ∑ a, 2 * baseProb E a = 1 := by
  have h : ∑ a, tau E a = (n:ℝ)+2 := by
    rw [Fintype.sum_prod_type]
    simpa [tau] using effects_mass E.property.1 E.property.2
  unfold baseProb
  rw [← mul_sum, ← sum_div, h]
  field_simp

theorem inc_meas (m : Mesh n N) (z : Pure (n+2)) (a : Outcome n O) (i : Label n N) :
    Measurable (fun E : Test n O => inc m z E a i) := by
  have ht := tau_meas z a
  have hd := dir_meas z a
  unfold inc increment parent ctrl affine first rest
  fun_prop

theorem inc_zero (m : Mesh n N) (z : Pure (n+2)) (E : Test n O) (a : Outcome n O)
    (ht : tau E a = 0) (i : Label n N) : inc m z E a i = 0 := by
  simp [inc, increment, parent, ctrl, ht]

theorem inc_bounds (m : Mesh n N) (z : Pure (n+2)) (E : Test n O) (a : Outcome n O)
    (i : Label n N) : inc m z E a i ∈ Set.Icc (0:ℝ) (baseProb E a) := by
  have ht : 0 ≤ tau E a := weight_nonneg _ _
  rcases ht.eq_or_lt with h|h
  · simp [inc_zero m z E a h.symm, baseProb, ← h]
  exact legal_increment _ _ m.o (frame_norm (dir z E a)) m.hh m.hs h m.hg m.small m.hb
    (chartRow m.o m.h) (fun l => (chart_stochastic m.hh m.hs m.hb l).1)
    (fun l => (chart_stochastic m.hh m.hs m.hb l).2) i

theorem inc_sparse (m : Mesh n N) (z : Pure (n+2)) (E : Test n O) (a : Outcome n O) :
    3*(univ.filter (fun i => inc m z E a i ≠ baseProb E a)).card ≤ buckets n m.G N := by
  have ht : 0 ≤ tau E a := weight_nonneg _ _
  rcases ht.eq_or_lt with h|h
  · simp [inc_zero m z E a h.symm, baseProb, ← h]
  have hG := lt_of_lt_of_le (by positivity : (0:ℝ) < 512*((n:ℝ)+1)^2) m.hg
  have hs := sparse_increment _ _ m.o (frame_norm (dir z E a)) m.hh m.hs h hG m.tube m.hb
    (chartRow m.o m.h) (fun l => (chart_stochastic m.hh m.hs m.hb l).1)
    (fun l => (chart_stochastic m.hh m.hs m.hb l).2)
  unfold buckets
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 3 hs).trans (Nat.le_succ _)


abbrev UnitBox (n : ℕ) := {t : Coord n // ∀ k, (t k).1 ∈ Set.Icc (0:ℝ) 1 ∧
    (t k).2 ∈ Set.Icc (0:ℝ) 1}

def row (m : Mesh n N) (b : Grid n N) (c : Child n) (t : UnitBox n) :=
  law (basis t.val) (refineCoeff c (chartDenom m.o m.h b))

theorem row_prob (m : Mesh n N) (b : Grid n N) (c : Child n) (t : UnitBox n) :
    (∀ i, 0 ≤ row m b c t i) ∧ ∑ i, row m b c t i = 1 :=
  law_probability (basis_pos _ t.property) (basis_total _) (refined_pos c
    (chart_positive m.hh m.hs m.hb b))

theorem basis_meas (i : Control n) : Measurable (fun t : UnitBox n => basis t.val i) := by
  apply Finset.measurable_prod
  intro j _
  have h : Measurable (fun t : UnitBox n => t.val j) :=
    (measurable_pi_apply j).comp measurable_subtype_coe
  have hp (i : Point 3) : Measurable (fun z : ℝ × ℝ => pairB z i) := by
    unfold pairB B
    split_ifs <;> fun_prop
  exact (hp (i j)).comp h

theorem row_meas (m : Mesh n N) (b : Grid n N) (c : Child n) (i : Control n) :
    Measurable (fun t : UnitBox n => row m b c t i) := by
  unfold row law Tensor.mass
  exact ((basis_meas i).mul measurable_const).div
    (univ.measurable_sum fun j _ => (basis_meas j).mul measurable_const)

structure Address (X : Type) [MeasurableSpace X] (n N : ℕ) where
  bc : X → Grid n N × Child n
  t : X → UnitBox n
  bm : Measurable bc
  tm : Measurable t

def send (m : Mesh n N) (s : Address X n N) (x : X) (l : Label n N) :=
  if s.bc x = (l.1,l.2.1) then row m l.1 l.2.1 (s.t x) l.2.2 else 0

theorem send_meas (m : Mesh n N) (s : Address X n N) (l : Label n N) :
    Measurable (fun x => send m s x l) := by
  apply Measurable.ite _ ((row_meas m l.1 l.2.1 l.2.2).comp s.tm) measurable_const
  exact s.bm (measurableSet_singleton _)

theorem send_sum (m : Mesh n N) (s : Address X n N) (x : X) (f : Label n N → ℝ) :
    (∑ i, send m s x i * f i) =
      ∑ j, row m (s.bc x).1 (s.bc x).2 (s.t x) j * f ((s.bc x).1,(s.bc x).2,j) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Child n) (α₂ := Control n)]
  obtain ⟨b,c,h⟩ : ∃ b c, s.bc x = (b,c) := ⟨_,_,rfl⟩
  simp only [send, h, Prod.mk.injEq, ite_mul, zero_mul]
  rw [sum_eq_single b]
  · simp
  · intro b' _ hne
    simp [Ne.symm hne]
  · simp

theorem send_total (m : Mesh n N) (s : Address X n N) (x : X) : ∑ i, send m s x i = 1 := by
  have he := send_sum m s x (fun _ => 1)
  simp only [mul_one] at he
  exact he.trans (row_prob _ _ _ _).2

theorem send_pos (m : Mesh n N) (s : Address X n N) (x : X) (i : Label n N) :
    0 ≤ send m s x i := by
  unfold send
  split
  · exact (row_prob _ _ _ _).1 _
  · exact le_rfl


/-- Shared reserve law fixed once for all levels in the coarse key. -/
structure Base (n : ℕ) where
  mesh : Mesh n 1
  w : ℝ
  hw : 1/2 ≤ w
  size : (2*(4*mesh.h*((n:ℝ)+1))+2*(mesh.G*mesh.h^2))*((n+2:ℕ):ℝ) ≤ 1/4

def originCell (n : ℕ) : Grid n 1 := fun _ => (0,0)

def initial (b : Base n) (z : Pure (n+2)) (E : Test n O) :=
  guarded (chartControls (tau E) (dir z E) b.mesh.o (originCell n) b.mesh.h) (tau E)
    (b.mesh.G*b.mesh.h^2)

theorem initial_spec (b : Base n) (z : Pure (n+2)) (E : Test n O) :
    let U := initial b z E
    (∀ a, 0 ≤ fallback U a) ∧ (∑ a, fallback U a) = 1 ∧
    (∀ i a, 0 ≤ adjust (fallback U) (U i) b.w a) ∧
    (∀ i, ∑ a, adjust (fallback U) (U i) b.w a = b.w) := by
  have hg : (n:ℝ)+1 ≤ b.mesh.G := by nlinarith [b.mesh.hg, Nat.cast_nonneg (α := ℝ) n]
  exact povm_fallback E.val z E.property.1 E.property.2 b.mesh.o (originCell n)
    b.mesh.h b.mesh.G b.w b.mesh.hh b.mesh.hs b.mesh.hb hg b.size b.hw

theorem reserve_meas (b : Base n) (z : Pure (n+2)) :
    Measurable (fun E : Test n O => fallback (initial b z E)) :=
  (coarse_meas z b.mesh.o (originCell n) b.mesh.h b.mesh.G (A := O)).comp measurable_subtype_coe

def fine (b : Base n) (m : Mesh n N) (s : Address X n N) (z : Pure (n+2)) :
    Public.Fine X (Test n O) (Outcome n O) (Label n N) (buckets n m.G N) where
  v := send m s
  q := inc m z
  b := baseProb
  r := fun E => fallback (initial b z E)
  hh := Nat.succ_le_succ (Nat.zero_le _)
  vm := send_meas m s
  qm := inc_meas m z
  bm := fun a => (tau_meas z a).div measurable_const
  rm := fun a => (measurable_pi_apply a).comp (reserve_meas b z)
  vp := send_pos m s
  vt := send_total m s
  qp := inc_bounds m z
  bp := fun E a => div_nonneg (weight_nonneg _ _) (by positivity)
  bt := fun E => (base_sum E).le
  rp := fun E => (initial_spec b z E).1
  rt := fun E => (initial_spec b z E).2.1
  sparse := inc_sparse m z


def coarseLaw (b : Base n) (t : UnitBox n) :=
  law (basis t.val) (chartDenom b.mesh.o b.mesh.h (originCell n))

theorem coarse_prob (b : Base n) (t : UnitBox n) :
    (∀ i, 0 ≤ coarseLaw b t i) ∧ ∑ i, coarseLaw b t i = 1 :=
  law_probability (basis_pos _ t.property) (basis_total _)
    (chart_positive b.mesh.hh b.mesh.hs b.mesh.hb _)

theorem coarse_meas_law (b : Base n) (i : Control n) :
    Measurable (fun t : UnitBox n => coarseLaw b t i) := by
  unfold coarseLaw law Tensor.mass
  exact ((basis_meas i).mul measurable_const).div
    (univ.measurable_sum fun j _ => (basis_meas j).mul measurable_const)

theorem initial_meas (b : Base n) (z : Pure (n+2)) (i : Control n) (a : Outcome n O) :
    Measurable (fun E : Test n O => initial b z E i a) := by
  have ht := tau_meas z a
  have hd := dir_meas z a
  unfold initial guarded chartControls parent ctrl affine first rest
  fun_prop

def corrected (b : Base n) (z : Pure (n+2)) (E : Test n O) (i : Control n) :=
  adjust (fallback (initial b z E)) (initial b z E i) b.w

theorem corrected_meas (b : Base n) (z : Pure (n+2)) (i : Control n) (a : Outcome n O) :
    Measurable (fun E : Test n O => corrected b z E i a) := by
  unfold corrected adjust
  exact (initial_meas b z i a).sub
    (((univ.measurable_sum (fun j _ => initial_meas b z i j)).sub measurable_const).mul
      ((measurable_pi_apply a).comp (reserve_meas b z)))

def base (b : Base n) (z : Pure (n+2)) (t : X → UnitBox n) (ht : Measurable t) :
    Public.Step X (Test n O) (Outcome n O) Unit (Fintype.card (Control n)) where
  enc _ x i := coarseLaw b (t x) ((Fintype.equivFin (Control n)).symm i)
  dec _ E i a := corrected b z E ((Fintype.equivFin (Control n)).symm i) a / b.w
  em _ _ := (coarse_meas_law b _).comp ht
  dm _ _ a := (corrected_meas b z _ a).div measurable_const
  ep _ x _ := (coarse_prob b (t x)).1 _
  dp _ E _ a := div_nonneg ((initial_spec b z E).2.2.1 _ a) (by linarith [b.hw])
  et _ x := by
    rw [Equiv.sum_comp (Fintype.equivFin (Control n)).symm (coarseLaw b (t x))]
    exact (coarse_prob b _).2
  dt _ E i := by
    rw [← sum_div]
    exact div_eq_of_eq_mul (by linarith [b.hw] : b.w ≠ 0)
      (by rw [one_mul]; exact (initial_spec b z E).2.2.2 _)

theorem base_mean (b : Base n) (z : Pure (n+2)) (t : X → UnitBox n) (ht : Measurable t)
    (x : X) (E : Test n O) (a : Outcome n O) :
    b.w * (base b z t ht).response x E a () =
      ∑ i, coarseLaw b (t x) i * corrected b z E i a := by
  have hw : b.w ≠ 0 := by linarith [b.hw]
  simp only [Public.Step.response, base, mul_sum]
  rw [← Equiv.sum_comp (Fintype.equivFin (Control n)).symm
    (fun i => coarseLaw b (t x) i * corrected b z E i a)]
  apply sum_congr rfl
  intro i _
  field_simp


def fraction (m : Mesh n N) := 1 - 2*m.G*(n+2:ℝ)*m.h^2
def nextFraction (m : Mesh n N) := 1 - 2*m.G*(n+2:ℝ)*(m.h/2)^2
def diff (m : Mesh n N) := 6 * m.G * (n+2:ℝ) * (m.h/2)^2

theorem difference (m : Mesh n N) : nextFraction m - fraction m = diff m := by
  unfold fraction nextFraction diff
  ring

def before (m : Mesh n N) (z : Pure (n+2)) (E : Test n O) (b : Grid n N) :=
  guarded (chartControls (tau E) (dir z E) m.o b m.h) (tau E) (m.G*m.h^2)

def after (m : Mesh n N) (z : Pure (n+2)) (E : Test n O) (l : Label n N)
    (a : Outcome n O) :=
  max ((∑ j, chartRow m.o m.h l j * chartControls (tau E) (dir z E) m.o l.1 m.h j a) -
    m.G * tau E a * (m.h/2)^2) 0

theorem inc_eq (m : Mesh n N) (z : Pure (n+2)) (E : Test n O) (l : Label n N)
    (a : Outcome n O) :
    (nextFraction m - fraction m)*inc m z E a l =
      after m z E l a - ∑ i, chartRow m.o m.h l i * before m z E l.1 i a := by
  have hG := lt_of_lt_of_le (by positivity : (0:ℝ) < 512*((n:ℝ)+1)^2) m.hg
  have hh := m.hh
  have hp : diff m ≠ 0 := by unfold diff; positivity
  rw [difference]
  unfold inc increment
  dsimp only
  unfold diff at hp ⊢
  rw [mul_div_cancel₀ _ hp]
  simp only [after, before, guarded, chartControls,
    show 4*(m.G*tau E a*(m.h/2)^2) = tau E a * (m.G*m.h^2) by ring]

def old (b : Base n) (m : Mesh n N) (z : Pure (n+2)) (E : Test n O)
    (cell : Grid n N) (i : Control n) :=
  adjust (fallback (initial b z E)) (before m z E cell i) (fraction m)

def newControl (b : Base n) (m : Mesh n N) (z : Pure (n+2)) (E : Test n O)
    (l : Label n N) :=
  adjust (fallback (initial b z E)) (after m z E l) (nextFraction m)

theorem adjusted_inc (b : Base n) (m : Mesh n N) (z : Pure (n+2)) (E : Test n O)
    (l : Label n N) (a : Outcome n O) :
    diff m * Compress.fill (fallback (initial b z E)) (fun o => inc m z E o l) a =
      newControl b m z E l a - ∑ j, chartRow m.o m.h l j * old b m z E l.1 j a := by
  unfold newControl old
  rw [adjust_increment _ _ _ _ _ _ (fun o => inc m z E o l)
    (chart_stochastic m.hh m.hs m.hb l).2 (inc_eq m z E l) a, difference]
  unfold adjust Compress.fill
  ring

def parentProb (m : Mesh n N) (s : Address X n N) (x : X) :=
  law (basis (parentCoord (s.bc x).2 (s.t x).val)) (chartDenom m.o m.h (s.bc x).1)

theorem fine_delta (b : Base n) (m : Mesh n N) (s : Address X n N) (z : Pure (n+2))
    (x : X) (E : Test n O) (a : Outcome n O) :
    diff m * (∑ i, (fine (O := O) b m s z).v x i *
      Compress.fill ((fine (O := O) b m s z).r E) (fun o => (fine (O := O) b m s z).q E o i) a) =
    (∑ j, row m (s.bc x).1 (s.bc x).2 (s.t x) j *
      newControl b m z E ((s.bc x).1,(s.bc x).2,j) a) -
    ∑ j, parentProb m s x j * old b m z E (s.bc x).1 j a := by
  simp only [fine]
  rw [send_sum, mul_sum]
  simp_rw [mul_left_comm (diff m) (row m _ _ _ _), adjusted_inc, mul_sub, sum_sub_distrib]
  congr 1
  exact transport (parentProb m s x) (row m (s.bc x).1 (s.bc x).2 (s.t x))
    (fun i => chartRow m.o m.h ((s.bc x).1,(s.bc x).2,i))
    (normalized _ _ (chart_positive m.hh m.hs m.hb (s.bc x).1))
    (fun j => old b m z E (s.bc x).1 j a)


structure Tower (X : Type) [MeasurableSpace X] (n : ℕ) where
  b : Base n
  hw : b.w ≤ 1
  t : X → UnitBox n
  ht : Measurable t
  m : ∀ r : ℕ, Mesh n (2^r)
  s : ∀ r : ℕ, Address X n (2^r)
  G : ∀ r, (m r).G = b.mesh.G
  h : ∀ r, (m r).h = b.mesh.h / 2^r
  w : b.w = fraction b.mesh

namespace Tower
variable (p : Tower X n)

def alphabet : ℕ → ℕ
  | 0 => Fintype.card (Control n)
  | r+1 => buckets n (p.m r).G (2^r)

def system (z : Pure (n+2)) : Public.System X (Test n O) (Outcome n O)
    (fun r => Label n (2^r)) p.alphabet where
  a := 1-p.b.w
  ha := ⟨sub_nonneg.mpr p.hw, by linarith [p.b.hw]⟩
  base := base p.b z p.t p.ht
  fine r := fine p.b (p.m r) (p.s r) z

theorem level_mass (r : ℕ) : Public.mass (1-p.b.w) (r+1) = diff (p.m r) := by
  rw [Public.mass, diff, p.h, p.G, p.w, fraction]
  rw [div_pow, one_pow, show (4:ℝ)^r = ((2:ℝ)^r)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num]
  field_simp
  ring

def prev (z : Pure (n+2)) (x : X) (E : Test n O) (a : Outcome n O) (r : ℕ) :=
  ∑ j, parentProb (p.m r) (p.s r) x j *
    old p.b (p.m r) z E ((p.s r).bc x).1 j a

def curr (z : Pure (n+2)) (x : X) (E : Test n O) (a : Outcome n O) (r : ℕ) :=
  let s := p.s r
  ∑ j, row (p.m r) (s.bc x).1 (s.bc x).2 (s.t x) j *
    newControl p.b (p.m r) z E ((s.bc x).1,(s.bc x).2,j) a

theorem delta (z : Pure (n+2)) (x : X) (E : Test n O) (a : Outcome n O) (r : ℕ) :
    Public.mass (p.system (O := O) z).a (r+1) * (p.system z).target x E a r =
    p.curr z x E a r - p.prev z x E a r := by
  change Public.mass (1-p.b.w) (r+1) * _ = _
  rw [p.level_mass]
  exact fine_delta _ _ _ _ _ _ _

theorem exact (z : Pure (n+2)) (x : X) (E : Test n O) (a : Outcome n O) (v : ℝ)
    (start : (∑ i, coarseLaw p.b (p.t x) i * corrected p.b z E i a) = p.prev z x E a 0)
    (link : ∀ r, p.curr z x E a r = p.prev z x E a (r+1))
    (limit : Filter.Tendsto (p.prev z x E a) Filter.atTop (nhds v)) :
    ∫ w, (p.system z).signal x E a w ∂(p.system (O := O) z).law.law = v := by
  apply Public.System.exact _ _ _ _ _ _ _ _ limit
  · change (1-(1-p.b.w))*(base p.b z p.t p.ht).response x E a () = _
    rw [sub_sub_cancel, base_mean, start]
  · intro r
    rw [p.delta, link]

theorem cost (r : ℕ) :
    p.alphabet r ≤ (Fintype.card (Control n) + (3 * budget n p.b.mesh.G + 1)) * (4^n)^r := by
  cases r with
  | zero => simp [alphabet]
  | succ r =>
    rw [alphabet, p.G]
    exact (dyadic_cost n _ r).trans (Nat.mul_le_mul (Nat.le_add_left _ _)
      (Nat.pow_le_pow_right (by positivity) (Nat.le_succ r)))


theorem tail (z : Pure (n+2)) (hn : 2 ≤ n) :
    Tail (p.system (O := O) z).law.law (fun w => p.alphabet w.level)
      (1 / (((n+2:ℕ):ℝ)-2)) := by
  let C := Fintype.card (Control n) + (3 * budget n p.b.mesh.G + 1)
  have hc : 1 ≤ (C:ℝ) := by exact_mod_cast (by unfold C; omega : 1 ≤ C)
  apply Public.Law.cost _ (by omega : 4 ≤ n+2) _ hc
  intro r
  have h := p.cost r
  rw [show ((n+2:ℕ):ℝ)-2 = (n:ℝ) by push_cast; ring, Real.rpow_natCast]
  exact_mod_cast h

theorem start (z : Pure (n+2)) (x : X) (E : Test n O) (a : Outcome n O)
    (hm : p.m 0 = p.b.mesh)
    (ht : (p.t x).val = parentCoord ((p.s 0).bc x).2 ((p.s 0).t x).val) :
    (∑ i, coarseLaw p.b (p.t x) i * corrected p.b z E i a) = p.prev z x E a 0 := by
  have hg : ((p.s 0).bc x).1 = originCell n := by
    funext i
    apply Prod.ext <;> exact @Subsingleton.elim (Fin 1) inferInstance _ _
  unfold prev parentProb old coarseLaw corrected
  rw [hm, hg, ht, p.w]
  rfl

end Tower
end PaperOne.ChartStep
end
end

section
-- Routing
open MeasureTheory Finset Filter Topology
noncomputable section
namespace PaperOne.Public
open PaperOne.POVM
variable {K X Y O T : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype O] [Fintype K] [DecidableEq K] {H : ℕ}

def indexKey (K : Type) [Fintype K] (H : ℕ) := Fintype.equivFinOfCardEq
    (α := K × Fin H) (show Fintype.card (K × Fin H) = Fintype.card K * H by simp)

/-- Send the active chart and coarse cube as a finite key beside the local message.
One public table can be shared across keys, since the key is selected from the input
before the table is consulted. -/
def route (s : K → Step X Y O T H) (key : X → K)
    (hm : ∀ k, MeasurableSet {x | key x = k}) :
    Step X Y O T (Fintype.card K * H) where
  enc t x j :=
    let p := (indexKey K H).symm j
    if key x = p.1 then (s p.1).enc t x p.2 else 0
  dec t y j :=
    let p := (indexKey K H).symm j
    (s p.1).dec t y p.2
  em t j := Measurable.ite (hm _) ((s _).em _ _) measurable_const
  dm t j o := (s _).dm _ _ _
  ep t x j := by dsimp; split; exact (s _).ep _ _ _; exact le_rfl
  dp t y j o := (s _).dp _ _ _ _
  et t x := by
    rw [← Equiv.sum_comp (indexKey K H), Fintype.sum_prod_type]
    simp [Step.et]
  dt t y j := (s _).dt _ _ _

theorem route_response (s : K → Step X Y O T H) (key : X → K)
    (hm : ∀ k, MeasurableSet {x | key x = k}) (x : X) (y : Y) (o : O) (t : T) :
    (route s key hm).response x y o t = (s (key x)).response x y o t := by
  unfold Step.response route
  rw [← Equiv.sum_comp (indexKey K H), Fintype.sum_prod_type]
  simp [ite_mul]

variable {d : ℕ} {I : ℕ → Type} [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)]
    {L : ℕ → ℕ}
variable (key : Pure d → K) (hm : ∀ k, MeasurableSet {x | key x = k})
    (s : K → Family d I L) (z : Pure d)

def routed (k n : ℕ) := route (fun c => (s c k).step n) key hm

def aliceK (w : Seed (Table I L)) (m : Density d) :=
  (POVM.lift z (routed key hm s 1 w.level)).enc w.table m

def bobK (k : ℕ) (w : Seed (Table I L)) (E : Measurement d (Fin k)) :=
  (POVM.lift z (routed key hm s k w.level)).dec w.table E

theorem aliceK_law (w : Seed (Table I L)) (m : Density d) :
    (∀ i, 0 ≤ aliceK key hm s z w m i) ∧ ∑ i, aliceK key hm s z w m i = 1 :=
  ⟨(POVM.lift z (routed key hm s 1 w.level)).ep _ _, (POVM.lift z (routed key hm s 1 w.level)).et _ _⟩

theorem bobK_law (k : ℕ) (w : Seed (Table I L)) (E : Measurement d (Fin k)) (i : Fin (Fintype.card K * L w.level)) :
    (∀ o, 0 ≤ bobK key hm s z k w E i o) ∧ ∑ o, bobK key hm s z k w E i o = 1 :=
  ⟨(POVM.lift z (routed key hm s k w.level)).dp _ _ _, (POVM.lift z (routed key hm s k w.level)).dt _ _ _⟩

theorem aliceK_m (j : ℕ) :
    Measurable (fun a : Seed (Table I L) × Density d =>
      if h : j < Fintype.card K * L a.1.level then aliceK key hm s z a.1 a.2 ⟨j,h⟩ else 0) := by
  apply measurable_from_prod_countable_right
  intro w
  by_cases h : j < Fintype.card K * L w.level
  · simp only [dite_eq_left h]
    exact (POVM.lift z (routed key hm s 1 w.level)).em w.table ⟨j,h⟩
  · simp only [dite_eq_right h]; exact measurable_const

theorem bobK_m (k j : ℕ) (o : Fin k) :
    Measurable (fun a : Seed (Table I L) × Measurement d (Fin k) =>
      if h : j < Fintype.card K * L a.1.level then bobK key hm s z k a.1 a.2 ⟨j,h⟩ o else 0) := by
  apply measurable_from_prod_countable_right
  intro w
  by_cases h : j < Fintype.card K * L w.level
  · simp only [dite_eq_left h]
    exact (POVM.lift z (routed key hm s k w.level)).dm w.table ⟨j,h⟩ o
  · simp only [dite_eq_right h]; exact measurable_const

theorem routed_exact (hd : 4 ≤ d) {A : ℝ} (ha : 1 ≤ A)
    (cost : ∀ r, (L r:ℝ) ≤ A * ((4:ℝ)^((d:ℝ)-2))^r)
    (same : ∀ c k, (s c k).a = (s (key z) 1).a)
    (enc : ∀ c k n, ((s c k).step n).enc = ((s c 1).step n).enc)
    (correct : ∀ k x (y : Measurement d (Fin k)) (o : Fin k × Fin d),
      (∫ w, (s (key x) k).signal x y o w ∂(s (key x) k).law.law) =
        weight (y.val o.1) o.2 * born x (state z (y.val o.1) o.2)) :
    Tail (s (key z) 1).law.law (fun w => Fintype.card K * L w.level) (1/((d:ℝ)-2)) ∧
      ∀ k (m : Density d) (E : Measurement d (Fin k)) (o : Fin k),
      (∫ w : Seed (Table I L), ∑ i, aliceK key hm s z w m i * bobK key hm s z k w E i o
        ∂(s (key z) 1).law.law) = traceProduct m.val (E.val o) := by
  have : Nonempty K := ⟨key z⟩
  have hK : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  refine ⟨(s (key z) 1).law.cost hd (fun n => Fintype.card K * L n)
    (one_le_mul_of_one_le_of_one_le hK ha) ?_, ?_⟩
  · intro r
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cost r) (by positivity)
  intro k m E o
  have e (w : Seed (Table I L)) :
      (∑ i, aliceK key hm s z w m i * bobK key hm s z k w E i o) =
        (POVM.lift z (routed key hm s k w.level)).response m E o w.table := by
    simp only [aliceK, bobK, POVM.lift, Step.response, routed, route, enc]
  simp_rw [e]
  refine lift_exact (μ := (s (key z) 1).law.law) (L := fun w => Fintype.card K * L w.level)
    (B := fun w => Table I L w.level) Seed.table z
    (fun w => routed key hm s k w.level) m E o (fun _ _ => measurable_of_countable _) ?_
  intro x l
  have law_eq : (s (key x) k).law = (s (key z) 1).law := by
    unfold System.law publicLaw
    congr 1
    exact same _ _
  rw [← law_eq]
  simp_rw [routed, route_response]
  exact correct k x E (o,l)

theorem routed_controls (hd : 4 ≤ d) {A : ℝ} (ha : 1 ≤ A)
    (cost : ∀ r, (L r:ℝ) ≤ A * ((4:ℝ)^((d:ℝ)-2))^r)
    (same : ∀ c k, (s c k).a = (s (key z) 1).a)
    (enc : ∀ c k n, ((s c k).step n).enc = ((s c 1).step n).enc)
    (controls : ∀ k x (y : Measurement d (Fin k)),
      Nonempty (Controls (s (key x) k) x y
        (fun o => weight (y.val o.1) o.2 * born x (state z (y.val o.1) o.2)))) :
    Tail (s (key z) 1).law.law (fun w => Fintype.card K * L w.level) (1/((d:ℝ)-2)) ∧
      ∀ k (m : Density d) (E : Measurement d (Fin k)) (o : Fin k),
      (∫ w : Seed (Table I L), ∑ i, aliceK key hm s z w m i * bobK key hm s z k w E i o
        ∂(s (key z) 1).law.law) = traceProduct m.val (E.val o) := by
  apply routed_exact key hm s z hd ha cost same enc
  intro k x y o
  exact (controls k x y).some.exact o

end PaperOne.Public
end
end

section
-- Fixed
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace PaperOne.Frame
noncomputable section
namespace PaperOne.Hilbert

variable {d : ℕ} (hd : 4 ≤ d)

theorem x_preserving : MeasurePreserving (Frame.x hd) (Frame.law d) (Frame.sphereLaw hd) :=
  ⟨Frame.xm hd, rfl⟩

theorem y_preserving {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    MeasurePreserving (Frame.y hd r hr) (Frame.law d) (Frame.sphereLaw hd) :=
  ⟨Frame.ym hd r hr, Frame.marginal hd r hr⟩

/-- Equality in the contraction for a fixed vector identifies its two pullbacks. -/
theorem fixed_iff {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (v : H hd) :
    operator hd hr v = v ↔
      ∀ᵐ g ∂Frame.law d, rep hd v (Frame.x hd g) = rep hd v (Frame.y hd r hr g) := by
  have ex : (fun g => X hd v g) =ᵐ[Frame.law d] (fun g => rep hd v (Frame.x hd g)) :=
    Lp.coeFn_compMeasurePreserving v (x_preserving hd)
  have ey : (fun g => Y hd hr v g) =ᵐ[Frame.law d] (fun g => rep hd v (Frame.y hd r hr g)) :=
    Lp.coeFn_compMeasurePreserving v (y_preserving hd hr)
  have e (u : H hd) : ⟪u,operator hd hr v⟫ = ⟪X hd u,Y hd hr v⟫ :=
    ContinuousLinearMap.adjoint_inner_right (X hd).toContinuousLinearMap u (Y hd hr v)
  constructor
  · intro h
    have he : X hd v = Y hd hr v := by
      have hz : ‖X hd v - Y hd hr v‖^2 = 0 := by
        rw [norm_sub_sq_real, ← e, h, real_inner_self_eq_norm_sq,
          (X hd).norm_map, (Y hd hr).norm_map]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
    rw [← he] at ey
    exact ex.symm.trans ey
  · intro h
    have he : X hd v = Y hd hr v := by
      apply Lp.ext
      filter_upwards [ex,h,ey] with g h1 h2 h3
      exact h1.trans (h2.trans h3.symm)
    exact ext_inner_left ℝ fun u => by rw [e, ← he, (X hd).inner_map_map]

theorem fixed_cut (v w : H hd)
    (hv : operator hd (right_mem_Icc.mpr zero_le_one) v = v)
    (hw : operator hd (right_mem_Icc.mpr zero_le_one) w = w) :
    ∃ u : H hd, operator hd (right_mem_Icc.mpr zero_le_one) u = u ∧
      rep hd u =ᵐ[Frame.sphereLaw hd]
      (fun z => (if rep hd v z = 0 then (1:ℝ) else 0) * rep hd w z) := by
  let s := {z | rep hd v z = 0}
  have hs : MeasurableSet s := measurableSet_eq_fun (measurable hd v) measurable_const
  have hi : MemLp (s.indicator (rep hd w)) 2 (Frame.sphereLaw hd) :=
    (Lp.memLp w).indicator hs.nullMeasurableSet
  let u := hi.toLp _
  have hu : rep hd u =ᵐ[Frame.sphereLaw hd]
      (fun z => (if rep hd v z = 0 then (1:ℝ) else 0) * rep hd w z) := by
    refine hi.coeFn_toLp.trans (Eventually.of_forall fun z => ?_)
    simp [Set.indicator,s]
  refine ⟨u,(fixed_iff hd _ u).mpr ?_,hu⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  filter_upwards [(fixed_iff hd h1 v).mp hv,(fixed_iff hd h1 w).mp hw,
    (x_preserving hd).quasiMeasurePreserving.ae hu,
    (y_preserving hd h1).quasiMeasurePreserving.ae hu] with g e1 e2 hx hy
  rw [hx, hy, e1, e2]

/-- Positivity holds at every overlap, in particular at the orthogonal orbit. -/
theorem operator_nonneg {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (v : H hd)
    (hv : ∀ᵐ z ∂Frame.sphereLaw hd, 0 ≤ rep hd v z) :
    ∀ᵐ z ∂Frame.sphereLaw hd, 0 ≤ rep hd (operator hd hr v) z := by
  let w := operator hd hr v
  let A := fun z => if rep hd w z < 0 then (1:ℝ) else 0
  have hm : Measurable A :=
    Measurable.ite (measurableSet_lt (measurable hd w) measurable_const)
      measurable_const measurable_const
  have ha (z) : A z ∈ Icc (0:ℝ) 1 := by unfold A; split <;> simp
  obtain ⟨u,hu⟩ := lift hd A hm ha
  have he : 0 ≤ ⟪u,w⟫ := by
    unfold w
    rw [pairing]
    apply integral_nonneg_of_ae
    filter_upwards [(x_preserving hd).quasiMeasurePreserving.ae hu,
      (y_preserving hd hr).quasiMeasurePreserving.ae hv] with g hx hy
    exact mul_nonneg (hx.symm ▸ (ha _).1) hy
  let f := fun z => -(rep hd u z * rep hd w z)
  have hf : Integrable f (Frame.sphereLaw hd) :=
    ((Lp.memLp u).integrable_mul (Lp.memLp w)).neg
  have hn : ∀ᵐ z ∂Frame.sphereLaw hd, 0 ≤ f z := by
    filter_upwards [hu] with z hz
    unfold f
    rw [hz]
    unfold A
    split <;> simp_all only [one_mul, zero_mul, neg_zero, le_refl, neg_nonneg]
    exact le_of_lt (by assumption)
  have hi : (∫ z, f z ∂Frame.sphereLaw hd) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    unfold f
    rw [integral_neg]
    exact neg_nonpos.mpr he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hf).mp hi
  filter_upwards [hz,hu] with z h e
  change 0 ≤ rep hd w z
  by_contra! h0
  unfold f at h
  rw [e, show A z = 1 by simp [A,h0], one_mul] at h
  change -rep hd w z = 0 at h
  linarith
end PaperOne.Hilbert
end
end

section
-- Realize
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace PaperOne.Frame
noncomputable section
namespace PaperOne.Hilbert
open Harmonics
variable {d : ℕ} (hd : 4 ≤ d) {U : Type*} (p : ℕ → U → H hd)

def realization
    (moment : ∀ r (hr : r ∈ Icc (0:ℝ) 1) k u, operator hd hr (p k u) =
      ∑ i ∈ Finset.range (k+1), weight d k i r • mixed p u i (k-i))
    (approx : ∀ r (hr : r ∈ Icc (0:ℝ) 1) v, operator hd hr v ∈
      closure (⋃ k, (levels p k : Set (H hd)))) : Realization p hd where
  rep x A := rep hd x =ᵐ[Frame.sphereLaw hd] A
  op _ hr := operator hd hr
  sym _ hr := symmetric hd hr
  con _ hr := contract hd hr
  action := moment
  approx := approx
  diag := by
    intro x y A B hx hy
    have e : (fun a => rep hd x a * rep hd y a) =ᵐ[Frame.sphereLaw hd]
        (fun a => A a * B a) := by
      filter_upwards [hx,hy] with a h1 h2
      rw [h1,h2]
    have hi : Integrable (fun a => rep hd x a * rep hd y a) (Frame.sphereLaw hd) :=
      (Lp.memLp x).integrable_mul (Lp.memLp y)
    exact ⟨hi.congr e, (integral_congr_ae e).symm⟩
  pair := by
    intro r hr x y A B hx hy
    have h1 : MeasurePreserving Prod.fst (Frame.pairLaw hd _ hr) (Frame.sphereLaw hd) := by
      refine ⟨measurable_fst,?_⟩
      rw [Frame.pairLaw, Measure.map_map measurable_fst ((Frame.xm hd).prodMk (Frame.ym hd _ hr))]
      rfl
    have h2 : MeasurePreserving Prod.snd (Frame.pairLaw hd _ hr) (Frame.sphereLaw hd) := by
      refine ⟨measurable_snd,?_⟩
      rw [Frame.pairLaw, Measure.map_map measurable_snd ((Frame.xm hd).prodMk (Frame.ym hd _ hr))]
      exact Frame.marginal hd _ hr
    have e : (fun a => rep hd x a.1 * rep hd y a.2) =ᵐ[Frame.pairLaw hd r hr]
        (fun a => A a.1 * B a.2) := by
      filter_upwards [h1.quasiMeasurePreserving.ae hx, h2.quasiMeasurePreserving.ae hy]
        with a h3 h4
      rw [h3,h4]
    refine ⟨(pair_integrable hd hr x y).congr e,?_⟩
    rw [← integral_congr_ae e, pairing]
    have ha := ((measurable hd x).comp measurable_fst).mul ((measurable hd y).comp measurable_snd)
    rw [Frame.pairLaw, integral_map (f := fun a => rep hd x a.1 * rep hd y a.2)
      ((Frame.xm hd).prodMk (Frame.ym hd _ hr)).aemeasurable ha.aestronglyMeasurable]

theorem expansion_reduction
    (moment : ∀ r (hr : r ∈ Icc (0:ℝ) 1) k u, operator hd hr (p k u) =
      ∑ i ∈ Finset.range (k+1), weight d k i r • mixed p u i (k-i))
    (approx : ∀ r (hr : r ∈ Icc (0:ℝ) 1) v, operator hd hr v ∈
      closure (⋃ k, (levels p k : Set (H hd))))
    (pos : ∀ v : H hd, (∀ᵐ z ∂Frame.sphereLaw hd, 0 ≤ rep hd v z) →
      ∀ᵐ z ∂Frame.sphereLaw hd, 0 ≤ rep hd (operator hd (left_mem_Icc.mpr zero_le_one) v) z)
    (cut : ∀ v w : H hd, operator hd (right_mem_Icc.mpr zero_le_one) v = v →
      operator hd (right_mem_Icc.mpr zero_le_one) w = w →
      ∃ z : H hd, operator hd (right_mem_Icc.mpr zero_le_one) z = z ∧
        rep hd z =ᵐ[Frame.sphereLaw hd] (fun a => (if rep hd v a = 0 then (1:ℝ) else 0) * rep hd w a)) :
    Frame.Expansion hd := by
  let M := realization hd p moment approx
  apply concrete_expansion hd p (fun i => moment _ (Frame.t_mem i))
    (fun i => approx _ (Frame.t_mem i))
  intro x y hx hy hz
  let v := fun r => if hr : 2*r ≤ d-2 then (M.smoothed y r hr).choose else 0
  have sm (r : ℕ) (hr : 2*r ≤ d-2) :
      M.op 1 (right_mem_Icc.mpr zero_le_one) (v r) = v r ∧
      (∀ n, layer (levels p) n (v r) = Radial.smooth d r n • layer (levels p) n y) ∧
      (r = 0 → v r = M.op 0 ⟨le_rfl, by norm_num⟩ y) := by
    simp only [v, dite_eq_left hr]
    exact (M.smoothed y r hr).choose_spec
  refine M.locality (x := x) (y := y) (A := rep hd x) (Filter.EventuallyEq.rfl)
    v (fun r => rep hd (v r)) (fun _ _ => Filter.EventuallyEq.rfl)
    (fun r hr => (sm r hr).1) (fun r hr => (sm r hr).2.1) ?_ ?_ hz
  · intro r hr
    obtain ⟨z,hz',he⟩ := cut (v r) (v (r+1)) (sm r (by omega)).1 (sm _ hr).1
    exact ⟨z,he,hz'⟩
  · rw [(sm 0 (by omega)).2.2 rfl]
    exact (hx.mono fun _ h => h.1).and (pos y (hy.mono fun _ h => h.1))


/-- The two inputs remaining here concern only the exact moment
operator on polynomial probes and the closure of their span. -/
theorem expansion_two_inputs
    (moment : ∀ r (hr : r ∈ Icc (0:ℝ) 1) k u, operator hd hr (p k u) =
      ∑ i ∈ Finset.range (k+1), weight d k i r • mixed p u i (k-i))
    (approx : ∀ r (hr : r ∈ Icc (0:ℝ) 1) v, operator hd hr v ∈
      closure (⋃ k, (levels p k : Set (H hd)))) :
    Frame.Expansion hd :=
  expansion_reduction hd p moment approx
    (operator_nonneg hd (left_mem_Icc.mpr zero_le_one)) (fixed_cut hd)

theorem converse_two_inputs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Binary μ (@born d))
    (moment : ∀ r (hr : r ∈ Icc (0:ℝ) 1) k u, operator hd hr (p k u) =
      ∑ i ∈ Finset.range (k+1), weight d k i r • mixed p u i (k-i))
    (approx : ∀ r (hr : r ∈ Icc (0:ℝ) 1) v, operator hd hr v ∈
      closure (⋃ k, (levels p k : Set (H hd)))) :
    (¬ Integrable (fun w => (P.L w : ℝ) ^ (1/((d:ℝ)-2))) μ) ∧
    ∀ b : ℝ, 1/((d:ℝ)-2) < b → ¬ Tail μ P.L b :=
  Frame.converse hd P (expansion_two_inputs hd p moment approx)

end PaperOne.Hilbert
end
end

section
-- Link
open Finset MeasureTheory
noncomputable section
namespace PaperOne.ChartStep.Tower
open Charts Tensor Numerator
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {n N M : ℕ} {O X : Type} [Fintype O] [MeasurableSpace X]

theorem child_denom (m : Mesh n N) (m' : Mesh n M) (b : Grid n N) (b' : Grid n M)
    (c : Child n) (hh : m'.h = m.h/2)
    (hb : childBase (node m.h m.o b) m.h c = node m'.h m'.o b') :
    refineCoeff c (chartDenom m.o m.h b) = chartDenom m'.o m'.h b' := by
  rw [show chartDenom m.o m.h b = coeffD (node m.h m.o b) m.h from
    funext (coeff_chart _ _ _)]
  funext i
  rw [denom_child, coeff_chart, hb, ← hh]

theorem child_controls (m : Mesh n N) (m' : Mesh n M) (b : Grid n N) (b' : Grid n M)
    (c : Child n) (hh : m'.h = m.h/2) (hg : m'.G = m.G)
    (hb : childBase (node m.h m.o b) m.h c = node m'.h m'.o b')
    (z : Pure (n+2)) (E : Test n O) (i : Control n) :
    after m z E (b,c,i) = before m' z E b' i := by
  funext a
  unfold after before POVM.guarded POVM.chartControls
  dsimp only
  rw [normalized_child _ _ _ _ _ _ _ m.hh m.hs m.hb, parent_eq, coeff_chart,
    hb, ← hh, hg]
  ring_nf

theorem child_adjust (baseKey : Base n) (m : Mesh n N) (m' : Mesh n M)
    (b : Grid n N) (b' : Grid n M) (c : Child n) (hh : m'.h = m.h/2) (hg : m'.G = m.G)
    (hb : childBase (node m.h m.o b) m.h c = node m'.h m'.o b')
    (z : Pure (n+2)) (E : Test n O) (i : Control n) :
    newControl baseKey m z E (b,c,i) = old baseKey m' z E b' i := by
  unfold newControl old
  rw [child_controls m m' b b' c hh hg hb z E i]
  unfold nextFraction fraction
  rw [← hh, hg]

variable (p : Tower X n)

theorem half (r : ℕ) : (p.m (r+1)).h = (p.m r).h/2 := by
  rw [p.h, p.h, pow_succ]
  field_simp

theorem link (z : Pure (n+2)) (x : X) (E : Test n O) (a : Outcome n O) (r : ℕ)
    (hb : childBase (node (p.m r).h (p.m r).o ((p.s r).bc x).1) (p.m r).h ((p.s r).bc x).2 =
      node (p.m (r+1)).h (p.m (r+1)).o ((p.s (r+1)).bc x).1)
    (ht : ((p.s r).t x).val = parentCoord ((p.s (r+1)).bc x).2 ((p.s (r+1)).t x).val) :
    p.curr z x E a r = p.prev z x E a (r+1) := by
  have hg : (p.m (r+1)).G = (p.m r).G := (p.G _).trans (p.G _).symm
  unfold curr prev
  dsimp only
  apply sum_congr rfl
  intro i _
  rw [child_adjust p.b (p.m r) (p.m (r+1)) _ _ _ (p.half r) hg hb z E i]
  unfold ChartStep.row parentProb
  rw [child_denom (p.m r) (p.m (r+1)) _ _ _ (p.half r) hb, ht]

theorem start_of_origin (z : Pure (n+2)) (x : X) (E : Test n O) (a : Outcome n O)
    (ho : (p.m 0).o = p.b.mesh.o)
    (ht : (p.t x).val = parentCoord ((p.s 0).bc x).2 ((p.s 0).t x).val) :
    (∑ i, coarseLaw p.b (p.t x) i * corrected p.b z E i a) = p.prev z x E a 0 := by
  have he : (p.m 0).h = p.b.mesh.h := by simpa using p.h 0
  have eq : p.m 0 = p.b.mesh := by
    have hg := p.G 0
    generalize p.m 0 = m at ho he hg ⊢
    generalize p.b.mesh = m' at ho he hg ⊢
    cases m
    cases m'
    simp only at ho he hg
    subst_vars
    rfl
  exact p.start z x E a eq ht
end PaperOne.ChartStep.Tower
end
end

section
-- Address
open MeasureTheory Finset
noncomputable section
namespace PaperOne.ChartStep
open Charts Tensor

set_option synthInstance.maxSize 4096
variable {n N : ℕ}

def bit (x : ℝ) : Fin 2 := if x ≤ 1/2 then 0 else 1
def rescale (x : ℝ) : ℝ := 2*x - (bit x).val

theorem bit_meas : Measurable bit :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

theorem rescale_meas : Measurable rescale := by
  unfold rescale
  exact (measurable_const.mul measurable_id).sub
    ((measurable_of_countable (fun j : Fin 2 => (j.val : ℝ))).comp bit_meas)

theorem rescale_bounds {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    rescale x ∈ Set.Icc (0:ℝ) 1 := by
  unfold rescale bit
  split <;> norm_num <;> constructor <;> linarith [hx.1,hx.2]

def bits (x : UnitBox n) : Child n :=
  fun k => (bit (x.val k).1,bit (x.val k).2)

def nextBox (x : UnitBox n) : UnitBox n :=
  ⟨fun k => (rescale (x.val k).1, rescale (x.val k).2),
    fun k => ⟨rescale_bounds (x.property k).1,rescale_bounds (x.property k).2⟩⟩

theorem meas_bits : Measurable (bits (n := n)) := by
  apply Measurable.of_eval
  intro k
  have h : Measurable (fun t : UnitBox n => t.val k) :=
    (measurable_pi_apply k).comp measurable_subtype_coe
  exact (bit_meas.comp h.fst).prodMk (bit_meas.comp h.snd)

theorem meas_nextBox : Measurable (nextBox (n := n)) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro k
  have h : Measurable (fun t : UnitBox n => t.val k) :=
    (measurable_pi_apply k).comp measurable_subtype_coe
  exact (rescale_meas.comp h.fst).prodMk (rescale_meas.comp h.snd)

theorem reconstruct (x : UnitBox n) : x.val = parentCoord (bits x) (nextBox x).val := by
  funext k
  apply Prod.ext <;> simp only [parentCoord,bits,nextBox,pairUp,up,rescale] <;> ring

def appendBit (i : Fin N) (j : Fin 2) : Fin (N*2) := ⟨2*i.val+j.val, by omega⟩
def appendGrid (b : Grid n N) (c : Child n) : Grid n (N*2) :=
  fun k => (appendBit (b k).1 (c k).1, appendBit (b k).2 (c k).2)

def addr (n : ℕ) : ∀ r : ℕ, Address (UnitBox n) n (2^r)
  | 0 => ⟨fun x => (originCell n,bits x),nextBox,measurable_const.prodMk meas_bits,meas_nextBox⟩
  | r+1 =>
    let s := addr n r
    ⟨fun x => (appendGrid (s.bc x).1 (s.bc x).2,bits (s.t x)),
      fun x => nextBox (s.t x),
      ((measurable_of_countable (fun v : Grid n (2^r) × Child n => appendGrid v.1 v.2)).comp
        s.bm).prodMk (meas_bits.comp s.tm),meas_nextBox.comp s.tm⟩

theorem addr_next (x : UnitBox n) (r : ℕ) :
    ((addr n (r+1)).bc x).1 = appendGrid ((addr n r).bc x).1 ((addr n r).bc x).2 := by
  rw [addr]

theorem addr_coord (x : UnitBox n) (r : ℕ) :
    ((addr n r).t x).val = parentCoord ((addr n (r+1)).bc x).2 ((addr n (r+1)).t x).val := by
  rw [addr]
  exact reconstruct _

theorem node_append (o : Fin (n+1) → ℂ) (h : ℝ) (b : Grid n N) (c : Child n) :
    node (h/2) o (appendGrid b c) = childBase (node h o b) h c := by
  funext k
  apply Complex.ext <;> simp [node,appendGrid,appendBit,lattice,childBase] <;> ring

def meshAt (m : Mesh n 1) (r : ℕ) : Mesh n (2^r) :=
  have h0 : 0 < m.h := m.hh
  have h1 : m.h / 2^r ≤ m.h := div_le_self h0.le (one_le_pow₀ (by norm_num))
  have hp : 0 < m.h / 2^r := by positivity
  { o := m.o
    h := m.h / 2^r
    G := m.G
    hh := hp
    hs := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le h1 2)
      (by positivity : (0:ℝ) ≤ (n:ℝ)+1)).trans m.hs
    hg := m.hg
    small := (mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ (n:ℝ)+1)).trans m.small
    tube := (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans m.tube
    hb := by
      intro k
      have hk := m.hb k
      push_cast at hk ⊢
      rw [div_mul_cancel₀ _ (by positivity)]
      simpa using hk }

def dyadic (b : Base n) (hw : b.w ≤ 1) (eq : b.w = fraction b.mesh) :
    Tower (UnitBox n) n where
  b := b
  hw := hw
  t := id
  ht := measurable_id
  m := meshAt b.mesh
  s := addr n
  G := fun _ => rfl
  h := fun _ => rfl
  w := eq

variable (b : Base n) (hw : b.w ≤ 1) (eq : b.w = fraction b.mesh)

theorem dyadic_origin (r : ℕ) : ((dyadic b hw eq).m r).o = b.mesh.o := rfl

theorem dyadic_node (x : UnitBox n) (r : ℕ) :
    let p := dyadic b hw eq
    childBase (node (p.m r).h (p.m r).o ((p.s r).bc x).1) (p.m r).h ((p.s r).bc x).2 =
      node (p.m (r+1)).h (p.m (r+1)).o ((p.s (r+1)).bc x).1 := by
  intro p
  rw [p.half]
  exact (node_append _ _ _ _).symm

variable {O : Type} [Fintype O]

theorem dyadic_start (z : Pure (n+2)) (x : UnitBox n) (E : Test n O) (a : Outcome n O) :
    (∑ i, coarseLaw b x i * corrected b z E i a) = (dyadic b hw eq).prev z x E a 0 :=
  (dyadic b hw eq).start_of_origin z x E a rfl (reconstruct x)

theorem dyadic_link (z : Pure (n+2)) (x : UnitBox n) (E : Test n O) (a : Outcome n O) (r : ℕ) :
    (dyadic b hw eq).curr z x E a r = (dyadic b hw eq).prev z x E a (r+1) :=
  (dyadic b hw eq).link z x E a r (dyadic_node b hw eq x r) (addr_coord x r)

theorem dyadic_exact (z : Pure (n+2)) (x : UnitBox n) (E : Test n O) (a : Outcome n O) (v : ℝ)
    (limit : Filter.Tendsto ((dyadic b hw eq).prev z x E a) Filter.atTop (nhds v)) :
    let p := dyadic b hw eq
    ∫ w, (p.system z).signal x E a w ∂(p.system (O := O) z).law.law = v :=
  (dyadic b hw eq).exact z x E a v (dyadic_start b hw eq z x E a)
    (dyadic_link b hw eq z x E a) limit

theorem child_point (o : Fin (n+1) → ℂ) (h : ℝ) (c : Child n) (t : Coord n) :
    Numerator.point (childBase o h c) (h/2) t =
      Numerator.point o h (parentCoord c t) := by
  funext k
  apply Complex.ext <;>
    simp [Numerator.point,childBase,parentCoord,pairUp,up,lattice] <;> ring

theorem dyadic_location (x : UnitBox n) (r : ℕ) :
    let p := dyadic b hw eq
    Numerator.point (node (p.m r).h (p.m r).o ((p.s r).bc x).1) (p.m r).h
        (parentCoord ((p.s r).bc x).2 ((p.s r).t x).val) =
      Numerator.point b.mesh.o b.mesh.h x.val := by
  intro p
  induction r with
  | zero =>
    have h0 : (p.m 0).h = b.mesh.h := by rw [p.h,pow_zero,div_one]; rfl
    have e0 : ((p.s 0).bc x).1 = originCell n := rfl
    have e1 : parentCoord ((p.s 0).bc x).2 ((p.s 0).t x).val = x.val := (reconstruct x).symm
    have e2 : node b.mesh.h (p.m 0).o (originCell n) = b.mesh.o := by
      change node b.mesh.h b.mesh.o (originCell n) = _
      funext i
      simp [node,originCell,lattice]
      exact Or.inr rfl
    rw [h0, e0, e1, e2]
  | succ r ih =>
    have en := dyadic_node b hw eq x r
    change childBase (node (p.m r).h (p.m r).o ((p.s r).bc x).1) (p.m r).h ((p.s r).bc x).2 =
      node (p.m (r+1)).h (p.m (r+1)).o ((p.s (r+1)).bc x).1 at en
    have et : ((p.s r).t x).val =
        parentCoord ((p.s (r+1)).bc x).2 ((p.s (r+1)).t x).val := addr_coord _ _
    rw [← en, ← et, p.half, child_point, ih]
end PaperOne.ChartStep
end
end

section
-- Limit
open MeasureTheory Filter Topology Finset
noncomputable section
namespace PaperOne.ChartStep
open Charts Tensor POVM

variable {n N : ℕ} {O X : Type} [Fintype O] [MeasurableSpace X]

theorem parentLaw (m : Mesh n N) (s : Address X n N) (x : X) :
    (∀ j, 0 ≤ parentProb m s x j) ∧ ∑ j, parentProb m s x j = 1 := by
  let b := (s.bc x).1
  let c := (s.bc x).2
  have e (j : Control n) : parentProb m s x j =
      ∑ i, row m b c (s.t x) i * chartRow m.o m.h (b,c,i) j :=
    normalized c _ (chart_positive m.hh m.hs m.hb b) j
  have hp := row_prob m b c (s.t x)
  constructor
  · intro j
    rw [e]
    exact sum_nonneg fun i _ => mul_nonneg (hp.1 i) ((chart_stochastic m.hh m.hs m.hb (b,c,i)).1 j)
  · simp_rw [e]
    rw [sum_comm]
    simp_rw [← mul_sum, fun i => (chart_stochastic m.hh m.hs m.hb (b,c,i)).2, mul_one]
    exact hp.2

def location (m : Mesh n N) (s : Address X n N) (x : X) :=
  Numerator.point (Charts.node m.h m.o (s.bc x).1) m.h (parentCoord (s.bc x).2 (s.t x).val)

theorem evaluate (m : Mesh n N) (s : Address X n N) (x : X)
    (z : Pure (n+2)) (E : Test n O) (a : Outcome n O) :
    (∑ i, parentProb m s x i * chartControls (tau E) (dir z E) m.o (s.bc x).1 m.h i a) =
      tau E a * born (POVM.node (location m s x)) (dir z E a) := by
  unfold parentProb chartControls
  rw [Numerator.born_eval _ _ _ _ _ _ m.hh m.hs m.hb, raw_overlap, ← raw_norm]
  have h := lt_of_lt_of_le zero_lt_one (raw_large (location m s x))
  unfold location at *
  field_simp

theorem guard_estimate (m : Mesh n N) (z : Pure (n+2)) (E : Test n O)
    (a : Outcome n O) (b : Grid n N) (i : Control n) :
    |before m z E b i a - chartControls (tau E) (dir z E) m.o b m.h i a| ≤
      tau E a * (m.G*m.h^2) := by
  have ht : 0 ≤ tau E a := sq_nonneg _
  have he := ctrl_error (dir z E a) _ i ht m.hs (greville_norm m.hh m.hb i b)
  have hp := (abs_le.mp he).1
  have hg : (n:ℝ)+1 ≤ m.G := by nlinarith [m.hg,Nat.cast_nonneg (α := ℝ) n]
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hg (sq_nonneg m.h)) ht
  have hb : 0 ≤ tau E a * born (POVM.node (Charts.node m.h (greville m.o m.h i) b)) (dir z E a) :=
    mul_nonneg ht (sq_nonneg _)
  have hG : 0 ≤ m.G := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn : 0 ≤ tau E a * (m.G*m.h^2) := by positivity
  unfold before guarded chartControls parent
  rw [abs_le]
  exact ⟨by linarith [le_max_left (ctrl (first (dir z E a)) (rest (dir z E a))
      (Charts.node m.h (greville m.o m.h i) b) i m.h (tau E a) - tau E a * (m.G*m.h^2)) 0],
    sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))⟩

def avgBefore (m : Mesh n N) (s : Address X n N) (x : X)
    (z : Pure (n+2)) (E : Test n O) (a : Outcome n O) :=
  ∑ i, parentProb m s x i * before m z E (s.bc x).1 i a

theorem avg_error (m : Mesh n N) (s : Address X n N) (x : X)
    (z : Pure (n+2)) (E : Test n O) (a : Outcome n O) :
    |avgBefore m s x z E a - tau E a * born (POVM.node (location m s x)) (dir z E a)| ≤
      tau E a * (m.G*m.h^2) := by
  rw [avgBefore, ← evaluate m s x z E a, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := parentLaw m s x
  calc
    _ ≤ ∑ i, parentProb m s x i * (tau E a * (m.G*m.h^2)) := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (h.1 _)]
      exact mul_le_mul_of_nonneg_left (guard_estimate m z E a _ i) (h.1 _)
    _ = _ := by rw [← sum_mul, h.2, one_mul]

namespace Tower
variable (p : Tower X n)

theorem prev_eq (z : Pure (n+2)) (x : X) (E : Test n O) (a : Outcome n O) (r : ℕ) :
    p.prev z x E a r =
      adjust (fallback (initial p.b z E)) (avgBefore (p.m r) (p.s r) x z E) (fraction (p.m r)) a := by
  unfold prev old adjust avgBefore
  simp only [mul_sub, ← mul_assoc, sum_sub_distrib]
  rw [← sum_mul, sum_sub_distrib, ← sum_mul, (parentLaw _ _ _).2, one_mul]
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset (Outcome n O)))]

theorem limit (z : Pure (n+2)) (x : X) (E : Test n O) (a : Outcome n O)
    (u : Fin (n+1) → ℂ) (loc : ∀ r, location (p.m r) (p.s r) x = u) :
    Tendsto (p.prev z x E a) atTop (𝓝 (tau E a * born (POVM.node u) (dir z E a))) := by
  let P := fun i => tau E i * born (POVM.node u) (dir z E i)
  have hp : ∑ i, P i = 1 := by
    rw [Fintype.sum_prod_type]
    exact effect_law E.property.1 E.property.2 z (POVM.node u)
  have hh : Tendsto (fun r => (p.m r).h) atTop (𝓝 0) := by
    simp_rw [p.h]
    simpa [div_eq_mul_inv] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul p.b.mesh.h
  have hw : Tendsto (fun r => fraction (p.m r)) atTop (𝓝 1) := by
    simp only [fraction,p.G]
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((hh.pow 2).const_mul (2*p.b.mesh.G*(n+2:ℝ)))
  have h (i : Outcome n O) : Tendsto (fun r => avgBefore (p.m r) (p.s r) x z E i)
      atTop (𝓝 (P i)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have he : Tendsto (fun r => tau E i * (p.b.mesh.G*(p.m r).h^2)) atTop (𝓝 0) := by
      simpa using ((hh.pow 2).const_mul p.b.mesh.G).const_mul (tau E i)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => norm_nonneg _) ?_
    intro r
    simpa only [P, loc, Real.norm_eq_abs, p.G] using avg_error (p.m r) (p.s r) x z E i
  have ht := tendsto_finsetSum univ (fun i _ => h i)
  rw [hp] at ht
  have he := (h a).sub ((ht.sub hw).mul_const (fallback (initial p.b z E) a))
  simp only [sub_self, zero_mul, sub_zero] at he
  exact he.congr' (Eventually.of_forall fun r => (p.prev_eq z x E a r).symm)
end Tower
end PaperOne.ChartStep
end
end

section
-- Cover
open MeasureTheory Finset
noncomputable section
namespace PaperOne.Cover
open Charts ChartStep

variable {n N : ℕ}

/-- The chart is indexed by a largest coordinate and a finite coarse cube. -/
abbrev Key (n N : ℕ) := Fin (n+2) × Grid n N
def perm (i : Fin (n+2)) := Equiv.swap 0 i

def maximal (x : Pure (n+2)) (k : ℕ) : Prop :=
  ∀ i, ‖x.val i‖ ≤ ‖x.val (Fin.ofNat (n+2) k)‖

theorem has_max (x : Pure (n+2)) : ∃ k, maximal x k := by
  obtain ⟨j,_,h⟩ := exists_max_image univ (fun i => ‖x.val i‖) univ_nonempty
  refine ⟨j.val,fun i => ?_⟩
  have e : Fin.ofNat (n+2) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [e]
  exact h i (mem_univ _)

open Classical in
/-- Select the first maximizer. Using the least natural number also resolves ties. -/
def pivot (x : Pure (n+2)) := Fin.ofNat (n+2) (Nat.find (has_max x))

theorem pivot_max (x : Pure (n+2)) (i : Fin (n+2)) : ‖x.val i‖ ≤ ‖x.val (pivot x)‖ := by
  classical
  exact Nat.find_spec (has_max x) i

theorem pivot_ne (x : Pure (n+2)) : x.val (pivot x) ≠ 0 := by
  intro h
  have v : x.val = 0 := by
    ext i
    have h' := pivot_max x i
    rw [h,norm_zero] at h'
    exact norm_le_zero_iff.mp h'
  have e := x.property
  rw [v,norm_zero] at e
  exact zero_ne_one e

theorem entry_meas (i : Fin (n+2)) : Measurable fun x : Pure (n+2) => x.val i :=
  ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).measurable

theorem pivot_meas : Measurable (pivot (n := n)) := by
  classical
  refine (measurable_of_countable (Fin.ofNat (n+2))).comp (measurable_find has_max ?_)
  intro k
  simp only [maximal,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (entry_meas i).norm (entry_meas _).norm

def ratio (x : Pure (n+2)) (i : Fin (n+1)) :=
  x.val (perm (pivot x) i.succ) / x.val (pivot x)

theorem ratio_meas (i : Fin (n+1)) : Measurable fun x : Pure (n+2) => ratio x i := by
  have h : Measurable (fun u : Pure (n+2) × Fin (n+2) =>
      u.1.val (perm u.2 i.succ) / u.1.val u.2) :=
    measurable_from_prod_countable_left fun j => (entry_meas (perm j i.succ)).div (entry_meas j)
  exact h.comp (measurable_id.prodMk pivot_meas)

theorem ratio_bound (x : Pure (n+2)) (i : Fin (n+1)) : ‖ratio x i‖ ≤ 1 := by
  rw [ratio,norm_div,div_le_iff₀ (norm_pos_iff.mpr (pivot_ne x)),one_mul]
  exact pivot_max _ _

def axis (N : ℕ) (u : ℝ) := (u+1)*N/2

/-- The right endpoint of the last interval remains in that interval. -/
def clamp (hN : 0 < N) (j : ℕ) : Fin N := ⟨min j (N-1), by omega⟩
def cell (hN : 0 < N) (u : ℝ) : Fin N := clamp hN ⌊axis N u⌋₊
def localCoord (hN : 0 < N) (u : ℝ) := axis N u - (cell hN u).val

theorem cell_meas (hN : 0 < N) : Measurable (cell hN) := by
  have h : Measurable (axis N) := by unfold axis; fun_prop
  have hf : Measurable (Nat.floor : ℝ → ℕ) := (show Monotone (Nat.floor : ℝ → ℕ) from fun _ _ h => Nat.floor_mono h).measurable
  exact (measurable_of_countable (clamp hN)).comp (hf.comp h)

theorem localCoord_meas (hN : 0 < N) : Measurable (localCoord hN) := by
  have h : Measurable (axis N) := by unfold axis; fun_prop
  exact h.sub ((measurable_of_countable (fun i : Fin N => (i.val:ℝ))).comp (cell_meas hN))

theorem localCoord_mem (hN : 0 < N) {u : ℝ} (hu : |u| ≤ 1) :
    localCoord hN u ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h1,h2⟩ := abs_le.mp hu
  have h : 0 ≤ axis N u := by
    unfold axis
    have : 0 ≤ u+1 := by linarith
    positivity
  have hu' : axis N u ≤ N := by unfold axis; nlinarith
  have h3 : ((N-1:ℕ):ℝ) = (N:ℝ)-1 := by rw [Nat.cast_sub hN,Nat.cast_one]
  have h4 := Nat.floor_le h
  have h5 := Nat.lt_floor_add_one (axis N u)
  simp only [Set.mem_Icc,localCoord,cell,clamp]
  rcases le_total ⌊axis N u⌋₊ (N-1) with e|e
  · rw [min_eq_left e]
    constructor <;> linarith
  · rw [min_eq_right e]
    have he : ((N-1:ℕ):ℝ) ≤ (⌊axis N u⌋₊:ℝ) := by exact_mod_cast e
    constructor <;> linarith

def key (hN : 0 < N) (x : Pure (n+2)) : Key n N :=
  (pivot x,fun i => (cell hN (ratio x i).re,cell hN (ratio x i).im))

def localBox (hN : 0 < N) (x : Pure (n+2)) : UnitBox n :=
  ⟨fun i => (localCoord hN (ratio x i).re,localCoord hN (ratio x i).im),
   fun i => ⟨localCoord_mem hN ((Complex.abs_re_le_norm _).trans (ratio_bound x i)),
     localCoord_mem hN ((Complex.abs_im_le_norm _).trans (ratio_bound x i))⟩⟩

theorem key_meas (hN : 0 < N) : Measurable (key (n := n) hN) := by
  apply pivot_meas.prodMk
  apply Measurable.of_eval
  intro i
  exact ((cell_meas hN).comp (Complex.continuous_re.measurable.comp (ratio_meas i))).prodMk
    ((cell_meas hN).comp (Complex.continuous_im.measurable.comp (ratio_meas i)))

theorem key_fiber (hN : 0 < N) (k : Key n N) :
    MeasurableSet {x | key hN x = k} :=
  (key_meas hN) (measurableSet_singleton k)

theorem localBox_meas (hN : 0 < N) : Measurable (localBox (n := n) hN) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  exact ((localCoord_meas hN).comp (Complex.continuous_re.measurable.comp (ratio_meas i))).prodMk
    ((localCoord_meas hN).comp (Complex.continuous_im.measurable.comp (ratio_meas i)))

def origin (b : Grid n N) (i : Fin (n+1)) : ℂ :=
  ⟨-1+2/(N:ℝ)*(b i).1.val, -1+2/(N:ℝ)*(b i).2.val⟩

theorem cell_inside (hN : 0 < N) (i : Fin N) :
    -1 ≤ -1 + 2/(N:ℝ)*i.val ∧ -1+2/(N:ℝ)*i.val+2/(N:ℝ) ≤ 1 := by
  have pos : 0 < (N:ℝ) := by exact_mod_cast hN
  have hi : (i.val:ℝ)+1 ≤ N := by exact_mod_cast i.isLt
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · field_simp
    linarith

theorem origin_box (hN : 0 < N) (b : Grid n N) :
    box (origin b) (2/(N:ℝ)) 1 := by
  intro k
  rw [Nat.cast_one, mul_one]
  exact ⟨(cell_inside hN (b k).1).1,(cell_inside hN (b k).1).2,cell_inside hN (b k).2⟩

theorem coord_eq (hN : 0 < N) (u : ℝ) :
    -1+2/(N:ℝ)*(cell hN u).val + 2/(N:ℝ)*localCoord hN u = u := by
  have pos : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold localCoord axis
  field_simp
  ring

theorem location (hN : 0 < N) (x : Pure (n+2)) :
    Numerator.point (origin (key hN x).2) (2/(N:ℝ)) (localBox hN x).val = ratio x := by
  funext i
  exact Complex.ext (coord_eq hN (ratio x i).re) (coord_eq hN (ratio x i).im)

theorem raw_eq (x : Pure (n+2)) (i : Fin (n+2)) :
    x.val (perm (pivot x) i) = x.val (pivot x) * POVM.raw (ratio x) i := by
  cases i using Fin.cases with
  | zero => simp [perm,POVM.raw]
  | succ j =>
    simp only [POVM.raw,WithLp.ofLp_toLp, Fin.cons_succ,ratio]
    field_simp [pivot_ne x]

/-- The selected local chart represents the input up to a permutation and a unit phase. -/
theorem phase (hN : 0 < N) (x : Pure (n+2)) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ i, x.val (perm (key hN x).1 i) =
      a * (POVM.node (Numerator.point (origin (key hN x).2) (2/(N:ℝ))
        (localBox hN x).val)).val i := by
  rw [location]
  let v := POVM.raw (ratio x)
  let a := x.val (pivot x) * (‖v‖:ℂ)
  have hv : (‖v‖:ℂ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (POVM.raw_large (ratio x))).ne'
  have e (i : Fin (n+2)) : x.val (perm (pivot x) i) =
      a * (POVM.node (ratio x)).val i := by
    rw [raw_eq]
    change x.val (pivot x) * v i = a * ((‖v‖:ℂ)⁻¹ * v i)
    unfold a
    field_simp
  refine ⟨a,?_,e⟩
  have hn : ‖a • (POVM.node (ratio x)).val‖^2 = ‖x.val‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Equiv.sum_comp (perm (pivot x)) (fun i => ‖x.val i‖^2)]
    exact sum_congr rfl fun i _ => congrArg (fun u : ℂ => ‖u‖^2) (e i).symm
  rw [norm_smul,(POVM.node _).property,x.property,mul_one] at hn
  nlinarith [norm_nonneg a]

end PaperOne.Cover
end
end

section
-- Permute
open MeasureTheory Finset Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace PaperOne.Permute
open POVM Public

variable {d : ℕ} {O : Type} [Fintype O]

def matrix (σ : Equiv.Perm (Fin d)) (M : Mat d) : Mat d := fun i j => M (σ i) (σ j)

theorem matrix_meas (σ : Equiv.Perm (Fin d)) : Measurable (matrix σ) := by
  unfold matrix
  fun_prop

theorem matrix_pos (σ : Equiv.Perm (Fin d)) {M : Mat d} (h : positive M) :
    positive (matrix σ M) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨v ∘ σ,rfl⟩

def density (σ : Equiv.Perm (Fin d)) (M : Density d) : Density d :=
  ⟨matrix σ M.val, matrix_pos σ M.property.1, by
    exact (Equiv.sum_comp σ (fun i => (M.val i i).re)).trans M.property.2⟩

theorem density_meas (σ : Equiv.Perm (Fin d)) : Measurable (density σ) :=
  ((matrix_meas σ).comp measurable_subtype_coe).subtype_mk

def test (σ : Equiv.Perm (Fin d)) (E : Measurement d O) : Measurement d O :=
  ⟨fun a => matrix σ (E.val a), fun a => matrix_pos σ (E.property.1 a), by
    intro i j
    simpa only [matrix, σ.injective.eq_iff] using E.property.2 (σ i) (σ j)⟩

theorem test_meas (σ : Equiv.Perm (Fin d)) : Measurable (test (O := O) σ) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro a
  exact (matrix_meas σ).comp (show Measurable (fun E : Measurement d O => E.val a)
    from (measurable_pi_apply a).comp measurable_subtype_coe)

theorem trace_invariant (σ : Equiv.Perm (Fin d)) (M E : Mat d) :
    traceProduct (matrix σ M) (matrix σ E) = traceProduct M E := by
  unfold traceProduct matrix
  simp_rw [fun i => Equiv.sum_comp σ (fun j => M (σ i) j * E j (σ i))]
  rw [Equiv.sum_comp σ (fun i => ∑ j, M i j * E j i)]

theorem matrix_phase (σ : Equiv.Perm (Fin d)) (x y : Pure d)
    (phase : ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ i, x.val (σ i) = a * y.val i) :
    matrix σ (rank x.val) = rank y.val := by
  obtain ⟨a,ha,he⟩ := phase
  funext i j
  have h : a * conj a = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha, one_pow, Complex.ofReal_one]
  simp only [matrix, rank, he, map_mul]
  linear_combination (y.val i * conj (y.val j)) * h

theorem pure_trace (x z : Pure d) {E : Mat d} (hE : positive E) :
    (∑ l, weight E l * born x (state z E l)) = traceProduct (rank x.val) E := by
  have h1 : ∀ i j, rank x.val i j * E j i =
      ∑ l, rank x.val i j * rank (col E l) j i := by
    intro i j
    rw [← reconstruct hE j i, mul_sum]
    rfl
  unfold traceProduct
  simp_rw [h1]
  conv_rhs =>
    arg 1
    enter [2,i]
    rw [sum_comm]
  rw [sum_comm]
  simp only [rank_trace, Complex.re_sum, Complex.ofReal_re]
  apply sum_congr rfl
  intro l _
  have eq := ray_born z x.val (col E l)
  have ex : ray z x.val = x := by
    apply Subtype.ext
    simpa [x.property] using ray_expand z x.val
  rw [ex, x.property, one_pow, one_mul] at eq
  exact eq.symm

theorem coarse_output (σ : Equiv.Perm (Fin d)) (x y z : Pure d)
    (phase : ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ i, x.val (σ i) = a * y.val i)
    (E : Measurement d O) (o : O) :
    (∑ l, weight ((test σ E).val o) l * born y (state z ((test σ E).val o) l)) =
      ∑ l, weight (E.val o) l * born x (state z (E.val o) l) := by
  rw [pure_trace y z ((test σ E).property.1 o), pure_trace x z (E.property.1 o),
    ← matrix_phase σ x y phase]
  exact trace_invariant σ _ _

variable {X : Type} [MeasurableSpace X] {T : Type} {H : ℕ}
  {I : ℕ → Type} [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)] {L : ℕ → ℕ}

variable (u : Pure d → X) (hu : Measurable u) (σ : Equiv.Perm (Fin d))

def pullStep (s : Step X (Measurement d O) (O × Fin d) T H) :
    Step (Pure d) (Measurement d O) (O × Fin d) T H where
  enc t x := s.enc t (u x)
  dec t E := s.dec t (test σ E)
  em t k := (s.em t k).comp hu
  dm t k o := (s.dm t k o).comp (test_meas σ)
  ep t x k := s.ep t (u x) k
  dp t E k o := s.dp t (test σ E) k o
  et t x := s.et t (u x)
  dt t E k := s.dt t (test σ E) k

def pullFine {J : Type} [Fintype J] (s : Fine X (Measurement d O) (O × Fin d) J H) :
    Fine (Pure d) (Measurement d O) (O × Fin d) J H where
  v x := s.v (u x)
  q E := s.q (test σ E)
  b E := s.b (test σ E)
  r E := s.r (test σ E)
  hh := s.hh
  vm i := (s.vm i).comp hu
  qm o i := (s.qm o i).comp (test_meas σ)
  bm o := (s.bm o).comp (test_meas σ)
  rm o := (s.rm o).comp (test_meas σ)
  vp x := s.vp (u x)
  vt x := s.vt (u x)
  qp E := s.qp (test σ E)
  bp E := s.bp (test σ E)
  bt E := s.bt (test σ E)
  rp E := s.rp (test σ E)
  rt E := s.rt (test σ E)
  sparse E := s.sparse (test σ E)

abbrev Local (d : ℕ) (X : Type) [MeasurableSpace X] (I : ℕ → Type)
    [∀ r, Fintype (I r)] (L : ℕ → ℕ) :=
  ∀ k, System X (Measurement d (Fin k)) (Fin k × Fin d) I L

def pull (s : Local d X I L) : Family d I L := fun k => {
  a := (s k).a
  ha := (s k).ha
  base := pullStep u hu σ (s k).base
  fine := fun r => pullFine u hu σ ((s k).fine r)
}

theorem pull_enc (s : Local d X I L) (k n : ℕ) :
    ((pull u hu σ s k).step n).enc = fun t x => ((s k).step n).enc t (u x) := by
  cases n <;> rfl

theorem pull_signal (s : Local d X I L) (k : ℕ) (x : Pure d) (E : Measurement d (Fin k))
    (o : Fin k × Fin d) (w : Seed (Table I L)) :
    (pull u hu σ s k).signal x E o w = (s k).signal (u x) (test σ E) o w := by
  rcases w with ⟨n,t⟩
  cases n <;> rfl

theorem pull_law (s : Local d X I L) (k : ℕ) :
    (pull u hu σ s k).law = (s k).law := rfl


variable {K : Type} [Fintype K] [DecidableEq K]
    (key : Pure d → K) (hm : ∀ k, MeasurableSet {x | key x = k})
    (s : K → Family d I L) (z : Pure d)

/-- The Cholesky refinement is coordinate-dependent. The original POVM
outcome, summed over the refinements, is invariant under relabeling. -/
theorem aggregate_exact (hd : 4 ≤ d) {A : ℝ} (ha : 1 ≤ A)
    (cost : ∀ r, (L r:ℝ) ≤ A * ((4:ℝ)^((d:ℝ)-2))^r)
    (same : ∀ c k, (s c k).a = (s (key z) 1).a)
    (enc : ∀ c k n, ((s c k).step n).enc = ((s c 1).step n).enc)
    (correct : ∀ k x (y : Measurement d (Fin k)) (o : Fin k),
      (∑ j, ∫ w, (s (key x) k).signal x y (o,j) w ∂(s (key x) k).law.law) =
        ∑ j, weight (y.val o) j * born x (state z (y.val o) j)) :
    Tail (s (key z) 1).law.law (fun w => Fintype.card K * L w.level) (1/((d:ℝ)-2)) ∧
      ∀ k (m : Density d) (E : Measurement d (Fin k)) (o : Fin k),
      (∫ w : Seed (Table I L), ∑ i, aliceK key hm s z w m i * bobK key hm s z k w E i o
        ∂(s (key z) 1).law.law) = traceProduct m.val (E.val o) := by
  have : Nonempty K := ⟨key z⟩
  have hK : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  refine ⟨(s (key z) 1).law.cost hd (fun n => Fintype.card K * L n)
    (one_le_mul_of_one_le_of_one_le hK ha) ?_, ?_⟩
  · intro r
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cost r) (by positivity)
  intro k m E o
  have e (w : Seed (Table I L)) :
      (∑ i, aliceK key hm s z w m i * bobK key hm s z k w E i o) =
        (POVM.lift z (routed key hm s k w.level)).response m E o w.table := by
    simp only [aliceK, bobK, POVM.lift, Step.response, routed, route, enc]
  simp_rw [e, lift_response, routed, route_response]
  let x := fun i => state z m.val i
  let f := fun i j => (s (key (x i)) k).signal (x i) E (o,j)
  have hi (i j : Fin d) : Integrable (f i j) (s (key z) 1).law.law :=
    bounded_integrable (measurable_of_countable _) (fun w =>
      ((s (key (x i)) k).step w.level).range _ _ _ _)
  change (∫ w, ∑ i, weight m.val i * ∑ j, f i j w ∂(s (key z) 1).law.law) = _
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_finsetSum _ (fun j _ => hi i j)).const_mul (weight m.val i)),
    mixed_born m.property.1 (E.property.1 o) z]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi i j)]
  have law_eq : (s (key (x i)) k).law = (s (key z) 1).law := by
    unfold System.law publicLaw
    congr 1
    exact same _ _
  rw [← law_eq]
  exact congrArg (weight m.val i * ·) (correct k (x i) E o)

variable (perm : K → Equiv.Perm (Fin d)) (S : K → Local d X I L)

def family (c : K) : Family d I L := pull u hu (perm c) (S c)

theorem global (hd : 4 ≤ d) {A : ℝ} (ha : 1 ≤ A)
    (cost : ∀ r, (L r:ℝ) ≤ A * ((4:ℝ)^((d:ℝ)-2))^r)
    (same : ∀ c k, (S c k).a = (S (key z) 1).a)
    (enc : ∀ c k n, ((S c k).step n).enc = ((S c 1).step n).enc)
    (y : Pure d → Pure d)
    (phase : ∀ x, ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ i, x.val (perm (key x) i) = a * (y x).val i)
    (correct : ∀ k x (E : Measurement d (Fin k)) (o : Fin k × Fin d),
      (∫ w, (S (key x) k).signal (u x) E o w ∂(S (key x) k).law.law) =
        weight (E.val o.1) o.2 * born (y x) (state z (E.val o.1) o.2)) :
    let P := family u hu perm S
    Tail (P (key z) 1).law.law (fun w => Fintype.card K * L w.level) (1/((d:ℝ)-2)) ∧
      ∀ k (m : Density d) (E : Measurement d (Fin k)) (o : Fin k),
      (∫ w : Seed (Table I L), ∑ i, aliceK key hm P z w m i * bobK key hm P z k w E i o
        ∂(P (key z) 1).law.law) = traceProduct m.val (E.val o) := by
  intro P
  apply aggregate_exact key hm P z hd ha cost same
  · intro c k n
    unfold P family
    rw [pull_enc, pull_enc, enc c k n]
  · intro k x E o
    unfold P family
    simp_rw [pull_signal, pull_law, correct k x (test (perm (key x)) E)]
    exact coarse_output _ x (y x) z (phase x) E o

end PaperOne.Permute
end
end

section
-- Concentrate
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace PaperOne.Frame
noncomputable section
namespace PaperOne.Hilbert
open PaperOne.Frame
variable {d : ℕ} (hd : 4 ≤ d)
local instance pureCompact (d : ℕ) : CompactSpace (Pure d) := by
  apply isCompact_iff_compactSpace.mp
  simpa only [Metric.sphere,dist_zero_right] using! isCompact_sphere (0 : Vec d) 1

def normal (d n : ℕ) : ℝ := ((n+(d-1)).choose (d-1) : ℝ)

theorem normal_pos (d n : ℕ) : 0 < normal d n := by
  unfold normal
  exact_mod_cast Nat.choose_pos (by omega : d-1 ≤ n+(d-1))

theorem born_cont : Continuous (fun p : Pure d × Pure d => born p.1 p.2) :=
  (((continuous_subtype_val.comp continuous_fst).inner
    (continuous_subtype_val.comp continuous_snd)).norm.pow 2)

theorem born_one_rotate (x y : Pure d) (h : born x y = 1) :
    ∃ (u : ℂ) (hu : ‖u‖ = 1), y = rotate u hu x := by
  have hx : x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [x.property]; norm_num)
  have hy : y.val ≠ 0 := norm_ne_zero_iff.mp (by rw [y.property]; norm_num)
  have he : ‖⟪x.val,y.val⟫_ℂ‖ = ‖x.val‖ * ‖y.val‖ := by
    rw [x.property,y.property,one_mul]
    unfold born at h
    nlinarith [norm_nonneg ⟪x.val,y.val⟫_ℂ]
  obtain ⟨u,_,e⟩ := (norm_inner_eq_norm_iff hx hy).mp he
  have hu := y.property
  rw [e,norm_smul,x.property,mul_one] at hu
  exact ⟨u,hu,Subtype.ext e⟩

theorem ray_modulus (f : Pure d → ℝ) (hf : Continuous f)
    (hp : ∀ x u hu, f (rotate u hu x) = f x) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ x y, |f x - f y| ≤ ε + C * (1-born x y) := by
  let s := {p : Pure d × Pure d | ε ≤ |f p.1 - f p.2|}
  have hc : Continuous (fun p : Pure d × Pure d => |f p.1 - f p.2|) :=
    ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs
  have hs : IsCompact s := (isClosed_le continuous_const hc).isCompact
  have hpos (p : Pure d × Pure d) (h : p ∈ s) : 0 < 1-born p.1 p.2 := by
    have hle := (born_mem p.1 p.2).2
    by_contra! hn
    obtain ⟨u,hu,e⟩ := born_one_rotate p.1 p.2 (by linarith)
    change ε ≤ |f p.1 - f p.2| at h
    rw [e,hp,sub_self,abs_zero] at h
    exact he.not_ge h
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn
    (hc.continuousOn.div ((continuous_const.sub born_cont).continuousOn)
      (fun p h => (hpos p h).ne'))
  refine ⟨|C|,fun x y => ?_⟩
  by_cases h : ε ≤ |f x - f y|
  · have hh := hC (x,y) h
    rw [Real.norm_eq_abs] at hh
    exact le_add_of_nonneg_of_le he.le
      ((div_le_iff₀ (hpos (x,y) h)).mp ((le_abs_self _).trans (hh.trans (le_abs_self _))))
  · exact (not_le.mp h).le.trans (le_add_of_nonneg_right
      (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (born_mem x y).2)))

theorem probe_mass (x : Pure d) (n : ℕ) :
    (∫ y, born x y ^ n ∂sphereLaw hd) = 1 / normal d n := by
  let i : Fin d := ⟨0,by omega⟩
  let F := fun g : U d => (‖Probe.X i i g‖^2)^n
  have hm : Measurable F := ((((Probe.xc i i).norm).pow 2).pow n).measurable
  have hb : Continuous (fun y => born x y ^ n) :=
    (born_cont.comp (continuous_const.prodMk continuous_id)).pow n
  rw [sphereLaw, integral_map (Frame.xm hd).aemeasurable hb.measurable.aestronglyMeasurable]
  obtain ⟨a,ha⟩ := Probe.as_coord i i x
  have mp : MeasurePreserving (fun g : Sample d => a*g.1) (law d) (haar d) :=
    (haar_left a).comp (measurePreserving_fst (ν := haar 1))
  have hi := integral_map (μ := law d) mp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [mp.map_eq] at hi
  change (∫ g, (‖⟪x.val,col g.1 i⟫_ℂ‖ ^ 2)^n ∂law d) = _
  simp_rw [ha]
  exact hi.symm.trans (Probe.haar_moment i i (by omega) n)

include hd in
theorem mass_ratio (n : ℕ) :
    normal d n / normal d (n+1) = ((n:ℝ)+1) / ((n:ℝ)+d) := by
  have h := Nat.choose_mul_succ_eq (n+(d-1)) (d-1)
  rw [show n+(d-1)+1-(d-1) = n+1 by omega, show n+(d-1)+1 = n+1+(d-1) by omega] at h
  have p : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp := normal_pos d (n+1)
  have he := congrArg (fun a : ℕ => (a:ℝ)) h
  simp only [Nat.cast_mul] at he
  rw [div_eq_div_iff hp.ne' (by positivity),mul_comm ((n:ℝ)+1)]
  unfold normal
  rw [show (n:ℝ)+d = ((n+1+(d-1):ℕ):ℝ) by
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : 1 ≤ d)]; ring,
    he,Nat.cast_add,Nat.cast_one]

theorem power_integrable (x : Pure d) (n : ℕ) :
    Integrable (fun y => born x y ^ n) (sphereLaw hd) :=
  ((born_cont.comp (continuous_const.prodMk continuous_id)).pow n).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem normalized_mass (x : Pure d) (n : ℕ) :
    (∫ y, normal d n * born x y ^ n ∂sphereLaw hd) = 1 := by
  rw [integral_const_mul, probe_mass, mul_one_div, div_self (normal_pos d n).ne']

theorem deficit (x : Pure d) (n : ℕ) :
    (∫ y, (1-born x y) * (normal d n * born x y ^ n) ∂sphereLaw hd) =
    ((d:ℝ)-1) / ((n:ℝ)+d) := by
  have h (y : Pure d) : (1-born x y) * (normal d n * born x y ^ n) =
      normal d n * born x y ^ n - normal d n * born x y ^ (n+1) := by ring
  simp_rw [h]
  rw [integral_sub ((power_integrable hd x n).const_mul _) ((power_integrable hd x (n+1)).const_mul _),
    normalized_mass, integral_const_mul, probe_mass, mul_one_div, mass_ratio hd]
  have p : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  field_simp
  ring

theorem kernel_cont (x : Pure d) (n : ℕ) :
    Continuous (fun y => normal d n * born x y ^ n) :=
  continuous_const.mul ((born_cont.comp (continuous_const.prodMk continuous_id)).pow n)

theorem concentrate_error (f : Pure d → ℝ) (hf : Continuous f) (ε C : ℝ)
    (he : ∀ x y, |f x - f y| ≤ ε + C * (1-born x y)) (n : ℕ) (x : Pure d) :
    dist (f x) (∫ y, f y * (normal d n * born x y ^ n) ∂sphereLaw hd) ≤
      ε + C * (((d:ℝ)-1) / ((n:ℝ)+d)) := by
  let K := fun y => normal d n * born x y ^ n
  have hk : Continuous K := kernel_cont x n
  have hK : Integrable K (sphereLaw hd) :=
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfK : Integrable (fun y => f y * K y) (sphereLaw hd) :=
    (hf.mul hk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD : Integrable (fun y => (1-born x y) * K y) (sphereLaw hd) :=
    ((continuous_const.sub (born_cont.comp (continuous_const.prodMk continuous_id))).mul
      hk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : (∫ y, f x * K y ∂sphereLaw hd) = f x := by
    rw [integral_const_mul, show (∫ y, K y ∂sphereLaw hd) = 1 from normalized_mass hd x n,
      mul_one]
  have h1 : (∫ y, ε * K y + C * ((1-born x y)*K y) ∂sphereLaw hd) =
      ε + C * (((d:ℝ)-1) / ((n:ℝ)+d)) := by
    rw [integral_add (hK.const_mul _) (hD.const_mul _), integral_const_mul ε, integral_const_mul C]
    unfold K
    rw [normalized_mass,deficit,mul_one]
  rw [Real.dist_eq, ← h0, ← h1]
  change |(∫ y, f x * K y ∂sphereLaw hd) - (∫ y, f y * K y ∂sphereLaw hd)| ≤ _
  rw [← integral_sub (hK.const_mul _) hfK]
  refine abs_integral_le_integral_abs.trans (integral_mono
    ((hK.const_mul _).sub hfK).abs ((hK.const_mul _).add (hD.const_mul _)) ?_)
  intro y
  change |f x * K y - f y * K y| ≤ ε * K y + C * ((1-born x y)*K y)
  have hKy : 0 ≤ K y := mul_nonneg (normal_pos d n).le (pow_nonneg (born_mem x y).1 _)
  rw [← sub_mul,abs_mul,abs_of_nonneg hKy, ← mul_assoc C, ← add_mul]
  exact mul_le_mul_of_nonneg_right (he x y) hKy

theorem concentrate (f : Pure d → ℝ) (hf : Continuous f)
    (hp : ∀ x u hu, f (rotate u hu x) = f x) :
    TendstoUniformly (fun n x => ∫ y, f y * (normal d n * born x y ^ n) ∂sphereLaw hd)
      f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  obtain ⟨C,hC⟩ := ray_modulus f hf hp (half_pos he)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+d) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (Nat.cast_nonneg d)) tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x := (d:ℝ)-1)).div_atTop ht).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (half_pos he))] with n hn
  intro x
  exact (concentrate_error hd f hf (ε/2) C hC n x).trans_lt (by linarith)
end PaperOne.Hilbert
end
end

section
-- Action
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace PaperOne.Frame PaperOne.Hilbert
noncomputable section
namespace PaperOne.Hilbert
open PaperOne.Frame PaperOne.Probe PaperOne.Harmonics

variable {d : ℕ} (hd : 4 ≤ d+1)

theorem first_meas : Measurable (@Probe.first d) :=
  Measurable.subtype_mk ((col_continuous (0 : Fin (d+1))).measurable)

theorem first_mp : MeasurePreserving Probe.first (haar (d+1)) (sphereLaw hd) := by
  refine ⟨first_meas, ?_⟩
  have mp : MeasurePreserving Prod.fst (law (d+1)) (haar (d+1)) := measurePreserving_fst
  rw [← mp.map_eq, Measure.map_map first_meas measurable_fst]
  rfl

theorem output_eq (k : ℕ) (u : Pure (d+1)) (r : ℝ) (s : Finset ℕ) :
    rep hd (∑ i ∈ s, weight (d+1) k i r • mixed (probe hd) u i (k-i)) =ᵐ[sphereLaw hd]
      fun z => ∑ i ∈ s, weight (d+1) k i r * born u z ^ i * (1-born u z)^(k-i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (weight (d+1) k i r • mixed (probe hd) u i (k-i))
      (∑ l ∈ s, weight (d+1) k l r • mixed (probe hd) u l (k-l)),
      Lp.coeFn_smul (weight (d+1) k i r) (mixed (probe hd) u i (k-i)),
      mixed_eq hd i (k-i) u,ih] with z h1 h2 h3 h4
    unfold rep at *
    rw [h1,Pi.add_apply,h2,Pi.smul_apply,smul_eq_mul,h3,h4,mul_assoc]

theorem perp_bound (j : Fin d) (v : Pure (d+1)) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (g : U (d+1)) (h : U d) :
    ‖⟪v.val,(Real.sqrt t : ℂ) • col g 0 +
      (Real.sqrt (1-t) : ℂ) • perpendicular g h j⟫_ℂ‖^2 ≤ 1 := by
  obtain ⟨w,hw⟩ := change_basis j h
  let z : Pure (d+1) := ⟨col (g*w) j.succ,col_norm _ _⟩
  have e : ⟪(Probe.first (g*w)).val,z.val⟫_ℂ = 0 := by
    change ⟪col (g*w) 0,col (g*w) j.succ⟫_ℂ = 0
    rw [col_inner, ite_eq_right (Fin.succ_ne_zero j).symm]
  rw [← (hw g).1,← (hw g).2]
  exact (born_mem v (tilt _ _ e t ht)).2

theorem test_integrable (j : Fin d) (v : Pure (d+1)) (k : ℕ) {r : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) 1) (a : H hd) :
    Integrable (Function.uncurry (Probe.test j v k r (rep hd a)))
      ((haar (d+1)).prod (haar d)) := by
  have mp : MeasurePreserving (Probe.first ∘ Prod.fst)
      ((haar (d+1)).prod (haar d)) (sphereLaw hd) :=
    (first_mp hd).comp measurePreserving_fst
  have hi := ((Lp.memLp a).comp_measurePreserving mp).integrable (by norm_num)
  have hc : Measurable (fun p : U (d+1) × U d => perpendicular p.1 p.2 j) := by
    unfold perpendicular
    apply Finset.measurable_fun_sum
    intro i _
    exact ((continuous_subtype_val.matrix_elem i j).measurable.comp measurable_snd).smul
      ((col_continuous i.succ).measurable.comp measurable_fst)
  apply hi.norm.mono'
  · apply Measurable.aestronglyMeasurable
    exact ((measurable hd a).comp mp.measurable).mul
      (((((continuous_const (y := v.val)).inner (𝕜 := ℂ) continuous_id).measurable.comp (((col_continuous 0).measurable.comp measurable_fst).const_smul
        (Real.sqrt r:ℂ) |>.add (hc.const_smul (Real.sqrt (1-r):ℂ)))).norm.pow_const 2).pow_const k)
  · filter_upwards with p
    unfold Function.uncurry Probe.test
    rw [norm_mul,Real.norm_eq_abs (_ ^ k),abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (sq_nonneg _) (perp_bound j v hr p.1 p.2))


/-- Remove the independent global phase from the second input. -/
theorem phase_pair (v : Pure (d+1)) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (g : Sample (d+1)) :
    born v (Frame.y hd r hr g) =
      ‖⟪v.val,(Real.sqrt r:ℂ) • col g.1 0 +
        (Real.sqrt (1-r):ℂ) • col g.1 (Fin.succ ⟨0,by omega⟩)⟫_ℂ‖^2 := by
  rw [Frame.y,rotate_born]
  rfl

theorem action_succ {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (k : ℕ) (u : Pure (d+1)) :
    operator hd hr (probe hd k u) =
      ∑ i ∈ Finset.range (k+1), weight (d+1) k i r • mixed (probe hd) u i (k-i) := by
  apply ext_inner_left ℝ
  intro a
  let j : Fin d := ⟨0, by omega⟩
  let f := fun g : U (d+1) => rep hd a (Probe.first g) *
    (‖⟪u.val,(Real.sqrt r:ℂ) • col g 0 +
      (Real.sqrt (1-r):ℂ) • col g j.succ⟫_ℂ‖^2)^k
  have hf : Measurable f := by
    apply ((measurable hd a).comp first_meas).mul
    exact (((continuous_const.inner (((col_continuous 0).const_smul (Real.sqrt r:ℂ)).add
      ((col_continuous j.succ).const_smul (Real.sqrt (1-r):ℂ)))).norm.pow 2).pow k).measurable
  have hy : rep hd (probe hd k u) =ᵐ[(law (d+1)).map (Frame.y hd r hr)]
      (fun z => born u z^k) := by rw [marginal]; exact probe_eq hd k u
  have e : ⟪a,operator hd hr (probe hd k u)⟫ = ∫ g, f g ∂haar (d+1) := by
    rw [pairing]
    have mp : MeasurePreserving Prod.fst (law (d+1)) (haar (d+1)) := measurePreserving_fst
    rw [← mp.map_eq,integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_of_ae_map (Frame.ym hd _ hr).aemeasurable hy] with g hg
    change rep hd (probe hd k u) (Frame.y hd r hr g) = born u (Frame.y hd r hr g)^k at hg
    rw [hg,phase_pair]
    rfl
  rw [e, weak_probe j (by omega : 3 ≤ d) u k hr (rep hd a)
    (test_integrable hd j u k hr a) hf]
  let w := ∑ i ∈ Finset.range (k+1), weight (d+1) k i r • mixed (probe hd) u i (k-i)
  change _ = ∫ z, rep hd a z * rep hd w z ∂sphereLaw hd
  rw [← (first_mp hd).map_eq, integral_map (f := fun z => rep hd a z * rep hd w z) (first_mp hd).measurable.aemeasurable
    ((measurable hd a).mul (measurable hd w)).aestronglyMeasurable]
  apply integral_congr_ae
  have h := output_eq hd k u r (Finset.range (k+1))
  filter_upwards [(first_mp hd).quasiMeasurePreserving.ae h] with g hg
  exact congrArg (fun b => rep hd a (Probe.first g) * b) hg.symm

theorem action {D : ℕ} (hD : 4 ≤ D) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (k : ℕ) (u : Pure D) :
    operator hD hr (probe hD k u) =
      ∑ i ∈ Finset.range (k+1), weight D k i r • mixed (probe hD) u i (k-i) := by
  cases D with
  | zero => omega
  | succ d => exact action_succ hD hr k u

theorem action_discrete {D : ℕ} (hD : 4 ≤ D) (n k : ℕ) (u : Pure D) :
    T hD n (probe hD k u) =
      ∑ i ∈ Finset.range (k+1), weight D k i (Frame.t n) • mixed (probe hD) u i (k-i) :=
  action hD _ (Frame.t_mem n) k u
end PaperOne.Hilbert
end
end

section
-- Phase
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace PaperOne.Frame
noncomputable section
namespace PaperOne.Hilbert
open PaperOne.Frame
variable {d : ℕ} (hd : 4 ≤ d)
def spin (u : U 1) (v : Pure d) := rotate (u.val 0 0) (phase_norm ((1:U 1),u)) v

theorem spin_cont (u : U 1) : Continuous (spin (d := d) u) :=
  by
    unfold spin rotate
    apply Continuous.subtype_mk
    change Continuous (fun x : Pure d => (u.val 0 0) • x.val)
    fun_prop

theorem spin_u (v : Pure d) : Continuous fun u => spin u v :=
  Continuous.subtype_mk ((continuous_subtype_val.matrix_elem 0 0).smul continuous_const) _

theorem spin_mul (u v : U 1) (a : Pure d) : spin u (spin v a) = spin (u*v) a := by
  apply Subtype.ext
  change u.val 0 0 • v.val 0 0 • a.val = (u.val * v.val) 0 0 • a.val
  rw [smul_smul, Matrix.mul_apply, Fin.sum_univ_one]

theorem spin_y {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (u : U 1) (g : Sample d) :
    spin u (y hd r hr g) = y hd r hr (g.1,u*g.2) :=
  spin_mul u g.2 _

theorem spin_mp (u : U 1) :
    MeasurePreserving (spin u) (sphereLaw hd) (sphereLaw hd) := by
  have hr : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  refine ⟨(spin_cont u).measurable, ?_⟩
  unfold sphereLaw
  rw [← marginal hd 1 hr, Measure.map_map (spin_cont u).measurable (ym hd _ _)]
  have h := (MeasurePreserving.comp
    (show MeasurePreserving (y hd _ hr) (law d) (sphereLaw hd) from ⟨ym hd _ _,marginal hd _ _⟩)
    ((MeasurePreserving.id (haar d)).prod (haar_left u))).map_eq
  rw [marginal hd 1 hr]
  convert h using 2
  exact funext (spin_y hd hr u)
  all_goals rfl

def col0 (g : U d) := x hd (g,1)

theorem col0_mp : MeasurePreserving (col0 hd) (haar d) (sphereLaw hd) := by
  have hm : Measurable (col0 hd) := (xm hd).comp (measurable_id.prodMk measurable_const)
  refine ⟨hm,?_⟩
  have hf : MeasurePreserving Prod.fst (law d) (haar d) := measurePreserving_fst
  rw [← hf.map_eq, Measure.map_map hm measurable_fst]
  rfl

theorem y_one (g : Sample d) : y hd 1 (right_mem_Icc.mpr zero_le_one) g =
    spin g.2 (col0 hd g.1) := by
  apply Subtype.ext
  simp [y,tilt,rotate,spin,col0,x,phase]

theorem raw_pair (v w : H hd) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    Integrable (fun g => rep hd v (x hd g) * rep hd w (y hd r hr g)) (law d) := by
  have hx : MeasurePreserving (x hd) (law d) (sphereLaw hd) := ⟨xm hd,rfl⟩
  have hy : MeasurePreserving (y hd r hr) (law d) (sphereLaw hd) :=
    ⟨ym hd _ _, marginal hd _ _⟩
  exact ((Lp.memLp v).comp_measurePreserving hx).integrable_mul
    ((Lp.memLp w).comp_measurePreserving hy)

theorem spin_unit (u : ℂ) (hu : ‖u‖ = 1) : ∃ v : U 1, v.val 0 0 = u := by
  refine ⟨⟨Matrix.of (fun _ _ => u), ?_⟩,rfl⟩
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  have h : i = j := Subsingleton.elim _ _
  simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.one_apply,h,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]

theorem int_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (h : MeasurePreserving φ μ ν)
    (f : β → ℝ) (hf : Measurable f) :
    (∫ a, f (φ a) ∂μ) = ∫ b, f b ∂ν := by
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

theorem test_phase (w : H hd) (f : Pure d → ℝ) (hf : Continuous f) :
    ∃ b : Pure d → ℝ, Continuous b ∧ (∀ x u hu, b (rotate u hu x) = b x) ∧
      (∫ x, f x * rep hd (operator hd (right_mem_Icc.mpr zero_le_one) w) x ∂sphereLaw hd) =
        ∫ x, b x * rep hd w x ∂sphereLaw hd := by
  have : CompactSpace (Pure d) := isCompact_iff_compactSpace.mp (by
    change IsCompact {y : Vec d | ‖y‖ = 1}
    simpa [Metric.sphere] using isCompact_sphere (0:Vec d) 1)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let b := fun x : Pure d => ∫ u, f (spin u x) ∂haar 1
  have hb : Continuous b := continuous_of_dominated (F := fun x u => f (spin u x))
    (fun x => (hf.comp (spin_u x)).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => hC _ (mem_univ _))
    (integrable_const C) (Eventually.of_forall fun u => hf.comp (spin_cont u))
  refine ⟨b,hb,?_,?_⟩
  · intro x u hu
    obtain ⟨v,hv⟩ := spin_unit u hu
    subst u
    change (∫ k, f (spin k (spin v x)) ∂haar 1) = b x
    simp_rw [spin_mul]
    exact int_mp (haar_right v) (fun k => f (spin k x)) (hf.comp (spin_u x)).measurable
  have hm : MemLp f 2 (sphereLaw hd) := MemLp.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x => hC x (mem_univ _))
  let v := hm.toLp f
  have hv : rep hd v =ᵐ[sphereLaw hd] f := hm.coeFn_toLp
  let hr : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hy : MeasurePreserving (y hd 1 hr) (law d) (sphereLaw hd) :=
    ⟨ym hd _ _,marginal hd _ _⟩
  have ha : (fun g => rep hd w (x hd g) * rep hd v (y hd 1 hr g)) =ᵐ[law d]
      (fun g => rep hd w (x hd g) * f (y hd 1 hr g)) := by
    filter_upwards [hy.quasiMeasurePreserving.ae_eq_comp hv] with g h
    exact congrArg (rep hd w (x hd g) * ·) h
  calc
    _ = ⟪v, operator hd hr w⟫ := by
      change _ = ∫ x, rep hd v x * rep hd (operator hd hr w) x ∂sphereLaw hd
      apply integral_congr_ae
      filter_upwards [hv] with x h
      rw [h]
    _ = ∫ g, rep hd w (x hd g) * f (y hd 1 hr g) ∂law d := by
      rw [← symmetric hd hr v w, real_inner_comm, pairing]
      exact integral_congr_ae ha
    _ = _ := by
      have hg := (raw_pair hd w v hr).congr ha
      unfold law at hg ⊢
      rw [integral_prod _ hg, ← int_mp (col0_mp hd)
        (fun x => b x * rep hd w x) (hb.measurable.mul (measurable hd w))]
      apply integral_congr_ae
      filter_upwards with g
      simp_rw [y_one]
      change (∫ u, rep hd w (col0 hd g) * f (spin u (col0 hd g)) ∂haar 1) = _
      rw [integral_const_mul, mul_comm]

def rotLp (u : U 1) (w : H hd) : H hd := Lp.compMeasurePreserving _ (spin_mp hd u) w

theorem rotLp_eq (u : U 1) (w : H hd) :
    rep hd (rotLp hd u w) =ᵐ[sphereLaw hd] (fun z => rep hd w (spin u z)) :=
  Lp.coeFn_compMeasurePreserving w (spin_mp hd u)

theorem op_rotate {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (u : U 1) (v w : H hd) :
    ⟪v,operator hd hr (rotLp hd u w)⟫ = ⟪v,operator hd hr w⟫ := by
  rw [pairing,pairing]
  have hy : MeasurePreserving (y hd r hr) (law d) (sphereLaw hd) :=
    ⟨ym hd _ _, marginal hd _ _⟩
  let F := fun g : Sample d => rep hd v (x hd g) * rep hd w (y hd r hr g)
  have hf : Measurable F := ((measurable hd v).comp (xm hd)).mul
    ((measurable hd w).comp (ym hd _ _))
  have h : MeasurePreserving (fun g : Sample d => (g.1,u*g.2)) (law d) (law d) :=
    (MeasurePreserving.id (haar d)).prod (haar_left u)
  refine Eq.trans ?_ (int_mp h F hf)
  apply integral_congr_ae
  filter_upwards [hy.quasiMeasurePreserving.ae_eq_comp (rotLp_eq hd u w)] with g hg
  change rep hd (rotLp hd u w) (y hd r hr g) = rep hd w (spin u (y hd r hr g)) at hg
  rw [hg, spin_y]
  rfl

theorem op_phase {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (w : H hd) :
    operator hd hr (operator hd (right_mem_Icc.mpr zero_le_one) w) = operator hd hr w := by
  apply ext_inner_left ℝ
  intro v
  rw [← symmetric hd hr, pairing]
  let h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have h := raw_pair hd (operator hd hr v) w h1
  unfold law at h ⊢
  rw [integral_prod_symm _ h]
  have hs (u : U 1) :
      (∫ g, rep hd (operator hd hr v) (x hd (g,u)) * rep hd w (y hd 1 h1 (g,u)) ∂haar d) =
      ⟪v,operator hd hr w⟫ := by
    rw [← op_rotate hd hr u v w, ← symmetric hd hr]
    have he := (col0_mp hd).quasiMeasurePreserving.ae_eq_comp (rotLp_eq hd u w)
    change _ = ∫ z, rep hd (operator hd hr v) z * rep hd (rotLp hd u w) z ∂sphereLaw hd
    rw [← int_mp (col0_mp hd) (fun z => rep hd (operator hd hr v) z * rep hd (rotLp hd u w) z)
      ((measurable hd _).mul (measurable hd _))]
    apply integral_congr_ae
    filter_upwards [he] with g hg
    rw [y_one]
    exact congrArg (rep hd (operator hd hr v) (col0 hd g) * ·) hg.symm
  simp_rw [hs]
  simp
end PaperOne.Hilbert
end
end

section
-- Annihilator
open MeasureTheory Filter Topology Set
open scoped PaperOne.Frame
noncomputable section
namespace PaperOne.Hilbert

theorem continuous_tests {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {w : X → ℝ} (hw : Measurable w) (hi : Integrable w μ)
    (h : ∀ f : X → ℝ, Continuous f → (∫ x, f x * w x ∂μ) = 0) :
    w =ᵐ[μ] 0 := by
  have total : (∫ x, w x ∂μ) = 0 := by simpa using h (fun _ => 1) continuous_const
  have zero_closed (s : Set X) (hs : IsClosed s) : (∫ x in s, w x ∂μ) = 0 := by
    rcases s.eq_empty_or_nonempty with he|hne
    · simp [he]
    let u := fun (n : ℕ) x => max (1 - n * Metric.infDist x s) 0
    have hu (n : ℕ) : Continuous (u n) :=
      (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt s))).max
        continuous_const
    have ht := tendsto_integral_of_dominated_convergence
      (F := fun n x => u n x * w x) (f := s.indicator w) (fun x => |w x|)
      (fun n => ((hu n).measurable.mul hw).aestronglyMeasurable) hi.abs
      (fun n => Eventually.of_forall fun x => by
        have ha : 0 ≤ u n x := le_max_right _ _
        have hb : u n x ≤ 1 := max_le
          (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg)) zero_le_one
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ha]
        exact mul_le_of_le_one_left (abs_nonneg _) hb)
      (Eventually.of_forall fun x => by
        by_cases hx : x ∈ s
        · simp [Set.indicator,hx,u,Metric.infDist_zero_of_mem hx]
        · rw [indicator_of_notMem hx]
          have hpos := (hs.notMem_iff_infDist_pos hne).mp hx
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
            (eventually_ge_atTop (1 / Metric.infDist x s)))] with n hn
          have hz := (div_le_iff₀ hpos).mp hn
          simp [u,max_eq_right (sub_nonpos.mpr hz)])
    simp_rw [fun n => h _ (hu n),integral_indicator hs.measurableSet] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have az (s : Set X) (hs : MeasurableSet s) : (∫ x in s, w x ∂μ) = 0 := by
    apply MeasurableSpace.induction_on_inter
      (C := fun s _ => (∫ x in s, w x ∂μ) = 0)
      (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
      isPiSystem_isClosed _ zero_closed _ _ s hs
    · simp
    · intro t ht ih
      rw [setIntegral_compl ht hi,total,ih,sub_zero]
    · intro t hd hm ih
      rw [integral_iUnion hm hd hi.integrableOn]
      simp [ih]
  let s := {x | 0 ≤ w x}
  have hs : MeasurableSet s := measurableSet_le measurable_const hw
  have e : (fun x => |w x|) = fun x => 2 * s.indicator w x - w x := by
    funext x
    by_cases hx : 0 ≤ w x
    · rw [indicator_of_mem (show x ∈ s from hx),abs_of_nonneg hx]; ring
    · rw [indicator_of_notMem (show x ∉ s from hx),abs_of_neg (lt_of_not_ge hx)]; ring
  have hz : (∫ x, |w x| ∂μ) = 0 := by
    rw [e, integral_sub ((hi.indicator hs).const_mul 2) hi,integral_const_mul,
      integral_indicator hs,az _ hs,total]
    ring
  have he := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => abs_nonneg (w x))
    hi.abs).mp hz
  filter_upwards [he] with x hx
  exact abs_eq_zero.mp hx

theorem annihilator {d : ℕ} (hd : 4 ≤ d) (w : H hd)
    (h : ∀ f : Pure d → ℝ, Continuous f → (∫ x, f x * rep hd w x ∂Frame.sphereLaw hd) = 0) :
    w = 0 := by
  have hz := continuous_tests (measurable hd w) ((Lp.memLp w).integrable (by norm_num)) h
  apply Lp.ext
  exact hz.trans (Lp.coeFn_zero _ _ _).symm
end PaperOne.Hilbert
end
end

section
-- Density
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace PaperOne.Frame
noncomputable section
namespace PaperOne.Hilbert
open Harmonics
variable {d : ℕ} (hd : 4 ≤ d)

theorem compact_unit (d : ℕ) : CompactSpace (Pure d) := by
  apply (isCompact_iff_compactSpace (s := {x : Vec d | ‖x‖ = 1})).mp
  rw [show {x : Vec d | ‖x‖ = 1} = Metric.sphere 0 1 from
    Set.ext fun _ => mem_sphere_zero_iff_norm.symm]
  exact isCompact_sphere _ _

theorem dual_probe (w : H hd) (hw : ∀ n u, ⟪probe hd n u,w⟫ = 0)
    (f : Pure d → ℝ) (hf : Continuous f) (C : ℕ → ℝ)
    (hlim : TendstoUniformly (fun n x =>
      ∫ y, f y * (C n * born x y ^ n) ∂Frame.sphereLaw hd) f atTop) :
    (∫ x, f x * rep hd w x ∂Frame.sphereLaw hd) = 0 := by
  let μ := Frame.sphereLaw hd
  let : CompactSpace (Pure d) := compact_unit d
  let b := fun n (x y : Pure d) => f y * (C n * born x y ^ n)
  let k := fun n x => ∫ y, b n x y ∂μ
  have hW : Integrable (rep hd w) μ := (Lp.memLp w).integrable (by norm_num)
  have hI (n : ℕ) : Integrable (Function.uncurry (fun x y =>
      b n x y * rep hd w x)) (μ.prod μ) := by
    have hb : Continuous (Function.uncurry (b n)) := by
      unfold Function.uncurry b born
      exact (hf.comp continuous_snd).mul (continuous_const.mul
        ((((continuous_subtype_val.comp continuous_fst).inner
          (continuous_subtype_val.comp continuous_snd)).norm.pow 2).pow n))
    obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
    exact (hW.comp_fst μ).bdd_mul hb.aestronglyMeasurable
      (Eventually.of_forall fun z => hM z (mem_univ z))
  have hK (n : ℕ) : Integrable (fun x => k n x * rep hd w x) μ := by
    have h := (hI n).integral_prod_left
    simp only [Function.uncurry_apply_pair, integral_mul_const] at h
    exact h
  have hZ (n : ℕ) : (∫ x, k n x * rep hd w x ∂μ) = 0 := by
    unfold k
    simp_rw [← integral_mul_const]
    rw [integral_integral_swap (hI n)]
    have h (y : Pure d) : (∫ x, b n x y * rep hd w x ∂μ) = 0 := by
      have e : (∫ x, rep hd (probe hd n y) x * rep hd w x ∂μ) = 0 := hw n y
      calc
        _ = ∫ x, (f y*C n) * (rep hd (probe hd n y) x * rep hd w x) ∂μ := by
          apply integral_congr_ae
          filter_upwards [probe_eq hd n y] with x hx
          rw [hx, show born y x = born x y by unfold born; rw [norm_inner_symm]]
          unfold b
          ring
        _ = 0 := by rw [integral_const_mul, e, mul_zero]
    simp_rw [h]
    exact integral_zero _ _
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have lim : Tendsto (fun n => ∫ x, k n x * rep hd w x ∂μ) atTop
      (𝓝 (∫ x, f x * rep hd w x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (M+1) * ‖rep hd w x‖) (Eventually.of_forall fun n => (hK n).aestronglyMeasurable)
      ?_ (hW.norm.const_mul _) (Eventually.of_forall fun x =>
        (hlim.tendsto_at x).mul_const _)
    filter_upwards [Metric.tendstoUniformly_iff.mp hlim 1 zero_lt_one] with n hn
    filter_upwards with x
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hh : dist (f x) (k n x) < 1 := hn x
    rw [dist_eq_norm] at hh
    calc
      _ = ‖f x - (f x-k n x)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hM x (mem_univ _)) hh.le)
  simp_rw [hZ] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds

theorem probe_closure {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (x : H hd)
    (h : ∀ w : H hd, (∀ n u, ⟪probe hd n u,w⟫ = 0) → operator hd hr w = 0) :
    operator hd hr x ∈ closure (⋃ n, (levels (probe hd) n : Set (H hd))) := by
  let S := levels (probe hd)
  have e := Submodule.coe_iSup_of_directed S (nested (probe hd)).directed_le
  rw [← e, ← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro w hw
  have hw' := (Submodule.mem_orthogonal _ _).mp hw
  have hz := h w (fun n u => hw' _
    (Submodule.mem_iSup_of_mem (n+1) (probe_mem (probe hd) n (n+1) u (Nat.lt_succ_self _))))
  rw [← symmetric hd hr, hz, inner_zero_left]

theorem density_reduction
    (test : ∀ (w : H hd) (f : Pure d → ℝ), Continuous f →
      ∃ b : Pure d → ℝ, Continuous b ∧ (∀ x u hu, b (rotate u hu x) = b x) ∧
        (∫ x, f x * rep hd (operator hd (right_mem_Icc.mpr zero_le_one) w) x ∂Frame.sphereLaw hd) =
          ∫ x, b x * rep hd w x ∂Frame.sphereLaw hd)
    (phase : ∀ {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (w : H hd),
      operator hd hr (operator hd (right_mem_Icc.mpr zero_le_one) w) = operator hd hr w)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (x : H hd) :
    operator hd hr x ∈ closure (⋃ n, (levels (probe hd) n : Set (H hd))) := by
  apply probe_closure hd hr x
  intro w hw
  have he : operator hd (right_mem_Icc.mpr zero_le_one) w = 0 := by
    apply annihilator hd
    intro f hf
    obtain ⟨b,hb,hp,eq⟩ := test w f hf
    rw [eq]
    exact dual_probe hd w hw b hb (normal d) (concentrate hd b hb hp)
  rw [← phase hr w, he, map_zero]

/-- Every angular averaging operator takes values in the closed span of
the ray probes. Averaging the input phase first leaves it unchanged. -/
theorem probe_density (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (x : H hd) :
    operator hd hr x ∈ closure (⋃ n, (levels (probe hd) n : Set (H hd))) :=
  density_reduction hd (test_phase hd) (fun h => op_phase hd h) r hr x

theorem haar_expansion : Frame.Expansion hd :=
  expansion_two_inputs hd (probe hd) (action hd) (probe_density hd)

include hd in
/-- Every measurable exact binary simulation in dimension d ≥ 4 has
infinite critical moment and cannot have a faster power-law tail. -/
theorem sharp_converse {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Binary μ (@born d)) :
    (¬ Integrable (fun w => (P.L w : ℝ) ^ (1/((d:ℝ)-2))) μ) ∧
    ∀ b : ℝ, 1/((d:ℝ)-2) < b → ¬ Tail μ P.L b :=
  Frame.converse hd P (haar_expansion hd)

end PaperOne.Hilbert
end
end

section
-- Params
open MeasureTheory Filter Topology
noncomputable section
namespace PaperOne.ChartStep
open Charts

def guardScale (n : ℕ) : ℝ := 512*((n:ℝ)+1)^2

/-- A dimension-dependent mesh certificate common to every coarse key. -/
structure Params (n N : ℕ) : Prop where
  pos : 0 < N
  hs : (2/(N:ℝ))^2*((n:ℝ)+1) ≤ 1
  small : (2/(N:ℝ))*((n:ℝ)+1) ≤ 1/128
  tube : width n (guardScale n)*(2/(N:ℝ)) ≤ 1/2
  mass : 1/2 ≤ 1 - 2*guardScale n*(n+2:ℝ)*(2/(N:ℝ))^2
  size : (2*(4*(2/(N:ℝ))*((n:ℝ)+1))+2*(guardScale n*(2/(N:ℝ))^2))*((n+2:ℕ):ℝ) ≤ 1/4

theorem eventually_params (n : ℕ) : ∀ᶠ N in atTop, Params n N := by
  have hh : Tendsto (fun N : ℕ => 2/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs := (hh.pow 2).mul_const ((n:ℝ)+1)
  have sm := hh.mul_const ((n:ℝ)+1)
  have ht := hh.const_mul (width n (guardScale n))
  have hw := ((hh.pow 2).const_mul (2*guardScale n*(n+2:ℝ))).const_sub 1
  have hb := (((((hh.const_mul 4).mul_const ((n:ℝ)+1)).const_mul 2).add
    (((hh.pow 2).const_mul (guardScale n)).const_mul 2)).mul_const ((n+2:ℕ):ℝ))
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_mul, sub_zero,
    add_zero] at hs sm ht hw hb
  filter_upwards [eventually_gt_atTop (0:ℕ), hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    sm.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/128)),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hw.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
    hb.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with N hN a b c e f
  exact ⟨hN,a.le,b.le,c.le,e.le,f.le⟩

theorem exists_params (n : ℕ) : ∃ N, Params n N := (eventually_params n).exists

namespace Params
variable {n N : ℕ} (p : Params n N)

def mesh (g : Grid n N) : Mesh n 1 where
  o := Cover.origin g
  h := 2/(N:ℝ)
  G := guardScale n
  hh := by have := p.pos; positivity
  hs := p.hs
  hg := le_rfl
  small := p.small
  tube := p.tube
  hb := Cover.origin_box p.pos g

def base (g : Grid n N) : Base n where
  mesh := p.mesh g
  w := fraction (p.mesh g)
  hw := p.mass
  size := p.size

theorem hw (g : Grid n N) : (p.base g).w ≤ 1 := by
  change 1 - 2*guardScale n*(n+2:ℝ)*(2/(N:ℝ))^2 ≤ 1
  unfold guardScale
  exact sub_le_self _ (by positivity)

theorem eq (g : Grid n N) : (p.base g).w = fraction (p.base g).mesh := rfl

def tower (g : Grid n N) : Tower (UnitBox n) n :=
  dyadic (p.base g) (p.hw g) (p.eq g)

theorem same_mass (g k : Grid n N) : (p.base g).w = (p.base k).w := rfl

theorem same_alphabet (g k : Grid n N) :
    (p.tower g).alphabet = (p.tower k).alphabet := by
  funext r
  cases r with
  | zero => rfl
  | succ r => rfl

end Params
end PaperOne.ChartStep
end
end

section
-- Complete
open MeasureTheory Finset Filter Topology
noncomputable section
namespace PaperOne
open POVM Public

/-- One shared probability law and finite alphabet per seed, independent of
the preparation, POVM and receiver arity. Padded coordinates specify joint
measurability even though the available message set varies by seed. -/
def Simulation (d : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (L : Ω → ℕ) (alice : ∀ w, Density d → Fin (L w) → ℝ)
    (bob : ∀ k w, Measurement d (Fin k) → Fin (L w) → Fin k → ℝ),
    IsProbabilityMeasure μ ∧ Measurable L ∧ (∀ w, 1 ≤ L w) ∧
    Tail μ L (1 / ((d:ℝ)-2)) ∧
    (∀ w m, (∀ i, 0 ≤ alice w m i) ∧ (∑ i, alice w m i) = 1) ∧
    (∀ k w E i, (∀ o, 0 ≤ bob k w E i o) ∧ (∑ o, bob k w E i o) = 1) ∧
    (∀ j : ℕ, Measurable (fun a : Ω × Density d =>
      if h : j < L a.1 then alice a.1 a.2 ⟨j,h⟩ else 0)) ∧
    (∀ k j : ℕ, ∀ o : Fin k, Measurable (fun a : Ω × Measurement d (Fin k) =>
      if h : j < L a.1 then bob k a.1 a.2 ⟨j,h⟩ o else 0)) ∧
    (∀ k (m : Density d) (E : Measurement d (Fin k)) (o : Fin k),
      (∫ w, ∑ i, alice w m i * bob k w E i o ∂μ) = traceProduct m.val (E.val o))

namespace Permute
variable {d : ℕ} {X : Type} [MeasurableSpace X]
    {I : ℕ → Type} [∀ r, Fintype (I r)] [∀ r, DecidableEq (I r)] {L : ℕ → ℕ}
    (u : Pure d → X) (hu : Measurable u)
    {K : Type} [Fintype K] [DecidableEq K]
    (key : Pure d → K) (hm : ∀ k, MeasurableSet {x | key x = k})
    (z : Pure d) (perm : K → Equiv.Perm (Fin d)) (S : K → Local d X I L)

theorem positive_length {T : Type} {n : ℕ} {Y O : Type} [MeasurableSpace Y] [Fintype O]
    (s : Step (Pure d) Y O T n) (t : T) (x : Pure d) : 1 ≤ n := by
  by_contra! h
  have he : n = 0 := by omega
  subst n
  simpa using s.et t x

include hu hm in
theorem complete (hd : 4 ≤ d) {A : ℝ} (ha : 1 ≤ A)
    (cost : ∀ r, (L r:ℝ) ≤ A * ((4:ℝ)^((d:ℝ)-2))^r)
    (same : ∀ c k, (S c k).a = (S (key z) 1).a)
    (enc : ∀ c k n, ((S c k).step n).enc = ((S c 1).step n).enc)
    (y : Pure d → Pure d)
    (phase : ∀ x, ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ i, x.val (perm (key x) i) = a * (y x).val i)
    (correct : ∀ k x (E : Measurement d (Fin k)) (o : Fin k × Fin d),
      (∫ w, (S (key x) k).signal (u x) E o w ∂(S (key x) k).law.law) =
        weight (E.val o.1) o.2 * born (y x) (state z (E.val o.1) o.2)) :
    Simulation d := by
  let P := family u hu perm S
  have hg := global u hu key hm z perm S hd ha cost same enc y phase correct
  exact ⟨Seed (Table I L), inferInstance, (P (key z) 1).law.law,
    (fun w => Fintype.card K * L w.level), aliceK key hm P z, bobK key hm P z,
    inferInstance, measurable_of_countable _, (fun w =>
      positive_length (routed key hm P 1 w.level) w.table z), hg.1,
    aliceK_law key hm P z, bobK_law key hm P z, aliceK_m key hm P z, bobK_m key hm P z, hg.2⟩

end Permute
end PaperOne
end
end

section
-- Single
open MeasureTheory Finset
noncomputable section
namespace PaperOne.ChartStep
open Charts Tensor POVM

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
variable {n : ℕ} (b : Base n) (hw : b.w ≤ 1) (eq : b.w = fraction b.mesh)
  (z : Pure (n+2))

theorem single (k : ℕ) (x : UnitBox n) (E : Test n (Fin k)) (a : Outcome n (Fin k)) :
    let p := dyadic b hw eq
    (∫ w, (p.system z).signal x E a w ∂(p.system (O := Fin k) z).law.law) =
      tau E a * born (POVM.node (Numerator.point b.mesh.o b.mesh.h x.val)) (dir z E a) :=
  dyadic_exact b hw eq z x E a _ ((dyadic b hw eq).limit z x E a _
    (dyadic_location b hw eq x))

theorem same_enc (k r : ℕ) :
    (((dyadic b hw eq).system (O := Fin k) z).step r).enc =
      (((dyadic b hw eq).system (O := Fin 1) z).step r).enc := by
  cases r <;> rfl

end PaperOne.ChartStep
end
end

section
-- Families
open MeasureTheory Finset
noncomputable section
namespace PaperOne.ChartStep.Params
open Charts Tensor POVM Permute Cover

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
variable {n N : ℕ} (p : Params n N) (z : Pure (n+2))
abbrev Tags (n : ℕ) := fun r : ℕ => Label n (2^r)

def Good (g : Grid n N) {L : ℕ → ℕ} (s : Local (n+2) (UnitBox n) (Tags n) L) : Prop :=
  (∀ k, (s k).a = 1-(p.base g).w) ∧
  (∀ k r, ((s k).step r).enc = ((s 1).step r).enc) ∧
  (∀ k (x : UnitBox n) (E : Test n (Fin k)) (a : Outcome n (Fin k)),
    (∫ w, (s k).signal x E a w ∂(s k).law.law) =
      tau E a * born (POVM.node (Numerator.point (origin g) (2/(N:ℝ)) x.val)) (dir z E a))

theorem local_exists (g : Grid n N) (L : ℕ → ℕ) (he : (p.tower g).alphabet = L) :
    ∃ s : Local (n+2) (UnitBox n) (Tags n) L, Good p z g s := by
  subst L
  exact ⟨fun k => (p.tower g).system (O := Fin k) z, fun _ => rfl,
    same_enc _ (p.hw g) (p.eq g) z, single _ (p.hw g) (p.eq g) z⟩

theorem alphabet_cost (g : Grid n N) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ r, ((p.tower g).alphabet r:ℝ) ≤ A * ((4:ℝ)^(((n+2:ℕ):ℝ)-2))^r := by
  let C := Fintype.card (Control n) + (3 * budget n (p.base g).mesh.G + 1)
  refine ⟨C, by exact_mod_cast (by unfold C; omega : 1 ≤ C), fun r => ?_⟩
  rw [show ((n+2:ℕ):ℝ)-2 = (n:ℝ) by push_cast; ring, Real.rpow_natCast]
  exact_mod_cast (p.tower g).cost r


include p z in
theorem achieve (hd : 4 ≤ n+2) : Simulation (n+2) := by
  let g := (key p.pos z).2
  obtain ⟨A,ha,hc⟩ := p.alphabet_cost g
  choose S hs using (fun c : Key n N =>
    p.local_exists z c.2 (p.tower g).alphabet (p.same_alphabet c.2 g))
  refine Permute.complete (localBox p.pos) (localBox_meas p.pos) (key p.pos)
    (key_fiber p.pos) z (fun c => perm c.1) S hd ha hc ?_ (fun c => (hs c).2.1)
    (fun x => POVM.node (Numerator.point (origin (key p.pos x).2)
      (2/(N:ℝ)) (localBox p.pos x).val)) (phase p.pos) ?_
  · intro c k
    rw [(hs c).1 k, (hs _).1 1]
    rfl
  · exact fun k x E o => (hs (key p.pos x)).2.2 k _ E o

theorem attainable {d : ℕ} (hd : 4 ≤ d) : Simulation d := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n+2 := ⟨d-2, by omega⟩
  obtain ⟨N,p⟩ := exists_params n
  exact p.achieve (POVM.node 0) hd

end PaperOne.ChartStep.Params
end
end

section
-- Sharp
open MeasureTheory
noncomputable section
namespace PaperOne

/-- A single jointly measurable protocol handles every state and finite POVM. -/
theorem achievability {d : ℕ} (hd : 4 ≤ d) : Simulation d :=
  ChartStep.Params.attainable hd

/-- Even binary rank-one measurements force infinite critical moment
and forbid every strictly larger tail exponent. -/
theorem obstruction {d : ℕ} (hd : 4 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Binary μ (@born d)) :
    (¬ Integrable (fun w => (P.L w : ℝ) ^ (1/((d:ℝ)-2))) μ) ∧
    ∀ b : ℝ, 1/((d:ℝ)-2) < b → ¬ Tail μ P.L b :=
  Hilbert.sharp_converse hd P

end PaperOne
end
end
