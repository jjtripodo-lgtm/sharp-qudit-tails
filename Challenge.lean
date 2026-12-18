module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Sharp communication tails for exact qudit simulation

A classical sender knows a state in complex dimension d. A receiver knows
a measurement with finitely many outcomes. They share a random seed, fixed
independently of both inputs, which determines the number L of available
messages. They must reproduce the quantum probabilities exactly for every
input pair. The question is how fast the probability of needing an alphabet
larger than x can decay as x grows.

For d ≥ 4 the optimal power is 1/(d−2). The first theorem supplies one protocol
for all states and measurements. The second rules out faster decay even when
the preparations are unit vectors and the receiver tests for a single ray.
The cost variable is the alphabet size at the seed, regardless of the input
or the message sampled.
-/

@[expose] public section
open MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
namespace PaperOne

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- For every real x ≥ 1 the probability of L > x is at most C times x to the
power −b, with a single finite nonnegative constant C. -/
def Tail (μ : Measure Ω) (L : Ω → ℕ) (b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    μ {w | x < (L w : ℝ)} ≤ ENNReal.ofReal (C * x ^ (-b))

/-- A public-seed protocol reproducing the first-outcome probability p on all
input pairs. A is the encoder and B gives the conditional probability of the
first outcome. The other outcome has probability 1 − B. Each coordinate is
jointly measurable in seed and input. Only labels 0 through L − 1 are used. -/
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

/-- The complex Hilbert space of dimension d in standard coordinates. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- Unit vector representatives of pure states. No phase invariance of the
binary protocol is assumed. -/
abbrev Pure (d : ℕ) := {x : Vec d // ‖x‖ = 1}

/-- Probability that the rank-one projector onto y accepts state x. -/
def born {d : ℕ} (x y : Pure d) := ‖⟪x.val, y.val⟫_ℂ‖^2

namespace POVM

/-- A complex square matrix with the coordinate measurable space. -/
abbrev Mat (d : ℕ) := Fin d → Fin d → ℂ
variable {d : ℕ}

/-- The Gram matrix of d vectors in complex dimension d. -/
def gram (v : Fin d → Vec d) : Mat d := fun i j => ⟪v i,v j⟫_ℂ

/-- Positive semidefiniteness via the Gram characterization. A matrix is
positive semidefinite exactly when it has the form V* V, with these vectors
as columns of V. A factorization witness is not an input to either party. -/
def positive (m : Mat d) := ∃ v, m = gram v

/-- Real part of the trace. Every diagonal entry of a Gram matrix is real. -/
def mass (m : Mat d) := ∑ i, (m i i).re

/-- Real part of the trace of the matrix product. For positive semidefinite
inputs the trace itself is real, as is seen by expanding both Gram factors
and summing squared absolute inner products. -/
def traceProduct (m e : Mat d) := (∑ i, ∑ j, m i j * e j i).re

variable {A : Type*} [Fintype A]

/-- The effects sum entrywise to the identity. -/
def complete (E : A → Mat d) := ∀ i j, ∑ a, E a i j = if i = j then 1 else 0

/-- All trace-one positive semidefinite matrices with the induced measurable space. -/
abbrev Density (d : ℕ) := {m : Mat d // positive m ∧ mass m = 1}

/-- Finite positive operator-valued measures indexed by O, with the induced
coordinate measurable space. Zero effects are permitted. -/
abbrev Measurement (d : ℕ) (O : Type) [Fintype O] :=
  {E : O → Mat d // (∀ a, positive (E a)) ∧ complete E}

end POVM
open POVM

/-- A single probability law, measurable positive alphabet size L and randomized
sender work for all states and all finite outcome counts k. Both parties use
probability distributions. Padding unused coordinates by zero expresses joint
measurability for each k. The last equality imposes the Born rule pointwise
in the two inputs. The tail exponent is 1/(d−2). -/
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

/-- For each d ≥ 4 a protocol exists with the critical power-law upper bound. -/
theorem achievability {d : ℕ} (hd : 4 ≤ d) : Simulation d :=
  by sorry

/-- Every exact jointly measurable binary protocol in dimension d ≥ 4 has
infinite critical moment and admits no larger tail exponent. Nonintegrability
expresses divergence because the powered alphabet size is nonnegative and
measurable. -/
theorem obstruction {d : ℕ} (hd : 4 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (P : Binary μ (@born d)) :
    (¬ Integrable (fun w => (P.L w : ℝ) ^ (1/((d:ℝ)-2))) μ) ∧
    ∀ b : ℝ, 1/((d:ℝ)-2) < b → ¬ Tail μ P.L b :=
  by sorry

end PaperOne
