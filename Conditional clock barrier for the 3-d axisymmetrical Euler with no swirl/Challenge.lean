/-
Copyright (c) 2026 Ovidiu-Neculai Avadanei.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ovidiu-Neculai Avadanei
-/
module

public import Mathlib

/-!
# Statements for independent comparison

This module contains the nine public theorem statements and their complete
mathematical definitions. Only the nine target proofs are deliberately omitted
for Palomar's Challenge/Solution comparison. The proved solution is exported
by `Solution`; production modules never import this Challenge.
-/

@[expose] public section

-- Match the normed-space instance used by the production statement imports.
attribute [local instance 1100] instPolynormableSpace

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace BoundedContinuousFunction
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

-- The source definitions live in separate modules. Reset only Lean's transient
-- auxiliary-proof cache at those boundaries to preserve generated proof names.

namespace ClockBarrier.Euler

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- Complete definition or proved helper: `ClockBarrier.Euler.classical_euler_on`. -/
def classical_euler_on (α : ℝ≥0) (T : ℝ)
    (u : ℝ → E₃ →ᵇ E₃) (p : ℝ → E₃ → ℝ) : Prop :=
  0 < T ∧ 0 < α ∧ α < 1 ∧
  ContinuousOn u (Ico 0 T) ∧
  (∃ D : ℝ → E₃ →ᵇ (E₃ →L[ℝ] E₃),
    ContinuousOn D (Ico 0 T) ∧
    (∀ t ∈ Ico 0 T, ∀ x, HasFDerivAt (u t) (D t x) x) ∧
    ∀ b ∈ Ico 0 T, ∃ H : ℝ≥0, ∀ t ∈ Icc 0 b, HolderWith H α (D t)) ∧
  (∀ t ∈ Ico 0 T, MemLp (u t) 2 volume) ∧
  (∀ t ∈ Ico 0 T, Tendsto
    (fun s => eLpNorm (fun x => u s x - u t x) 2 volume)
    (𝓝[Ico 0 T] t) (𝓝 0)) ∧
  (∀ t ∈ Ico 0 T, Differentiable ℝ (p t)) ∧
  ContinuousOn (fun q : ℝ × E₃ => gradient (p q.1) q.2) (Ico 0 T ×ˢ univ) ∧
  (∀ t ∈ Ico 0 T, ∀ x,
    HasDerivWithinAt (fun s => u s x)
      (-(fderiv ℝ (u t) x) (u t x) - gradient (p t) x) (Ico 0 T) t) ∧
  ∀ t ∈ Ico 0 T, ∀ x,
    LinearMap.trace ℝ E₃ (fderiv ℝ (u t) x).toLinearMap = 0

end ClockBarrier.Euler

namespace ClockBarrier.Euler

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- Complete definition or proved helper: `ClockBarrier.Euler.axisymmetric_no_swirl`. -/
def axisymmetric_no_swirl (f : E₃ → E₃) : Prop :=
  ∃ v w : ℝ → ℝ → ℝ, ∀ r : ℝ, 0 ≤ r → ∀ θ z : ℝ,
    f !₂[r * Real.cos θ, r * Real.sin θ, z] =
      !₂[v r z * Real.cos θ, v r z * Real.sin θ, w r z]

end ClockBarrier.Euler

namespace ClockBarrier.Euler

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- Complete definition or proved helper: `ClockBarrier.Euler.z_reflection_symmetric`. -/
def z_reflection_symmetric (f : E₃ → E₃) : Prop :=
  ∀ x : E₃, f !₂[x 0, x 1, -x 2] = !₂[f x 0, f x 1, -f x 2]

end ClockBarrier.Euler

namespace ClockBarrier.Euler

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- Complete definition or proved helper: `ClockBarrier.Euler.axisDyadicBlock`. -/
def axisDyadicBlock (J : {j : ℝ // 0 < j}) (z : ℝ) (k n : ℤ) : Set E₃ :=
  {a | (2 : ℝ) ^ n ≤ |a 2 - z| ∧ |a 2 - z| < 2 * (2 : ℝ) ^ n ∧
    (2 : ℝ) ^ k * J.val ^ 3 * (2 : ℝ) ^ n ≤ Real.sqrt ((a 0)^2 + (a 1)^2) ∧
    Real.sqrt ((a 0)^2 + (a 1)^2) < 2 * ((2 : ℝ) ^ k * J.val ^ 3 * (2 : ℝ) ^ n)}

end ClockBarrier.Euler

namespace ClockBarrier.Euler

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- Complete definition or proved helper: `ClockBarrier.Euler.axisClockBlock`. -/
def axisClockBlock (Φ : E₃ → E₃) (J : {j : ℝ // 0 < j})
    (z : ℝ) (L ℓ : {r : ℝ // 0 < r}) (k n : ℤ) : Set E₃ :=
  axisDyadicBlock J z k n ∩ {a | ‖a - !₂[0, 0, z]‖ ≤ ℓ.val} ∩
    {a | ‖Φ a - Φ !₂[0, 0, z]‖ ≤ L.val}

end ClockBarrier.Euler

namespace ClockBarrier.Euler

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- Complete definition or proved helper: `ClockBarrier.Euler.vorticity`. -/
noncomputable def vorticity (u : E₃ → E₃)
    (_hpartial : ∀ x : E₃, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun s : ℝ => u (x + s • EuclideanSpace.single i 1) j) 0)
    (x : E₃) : E₃ :=
  let D := fun i j : Fin 3 =>
    deriv (fun s : ℝ => u (x + s • EuclideanSpace.single i 1) j) 0
  !₂[D 1 2 - D 2 1, D 2 0 - D 0 2, D 0 1 - D 1 0]

end ClockBarrier.Euler

namespace ClockBarrier.Geometry

section
attribute [local instance 1100] IsModuleTopology.toContinuousSMul

/-- Complete definition or proved helper: `ClockBarrier.Geometry.hasDerivAt_component_line`. -/
theorem hasDerivAt_component_line
    {u : E₃ → E₃} {A : E₃ →L[ℝ] E₃} {x : E₃}
    (hu : HasFDerivAt u A x) (v : E₃) (j : Fin 3) :
    HasDerivAt (fun s : ℝ => u (x + s • v) j) (A v j) 0 := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hx : HasFDerivAt u A (x + (0 : ℝ) • v) := by simpa only [zero_smul, add_zero] using hu
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt 0
    (hx.comp_hasDerivAt 0 hline)

end

end ClockBarrier.Geometry

namespace ClockBarrier.Euler

open ClockBarrier.Geometry

/-- Complete definition or proved helper: `ClockBarrier.Euler.classical_euler_on.cartesian_partials`. -/
theorem classical_euler_on.cartesian_partials
    {α : ℝ≥0} {T : ℝ} {u : ℝ → E₃ →ᵇ E₃} {p : ℝ → E₃ → ℝ}
    (h : classical_euler_on α T u p) (t : ℝ) (ht : t ∈ Ico 0 T) :
    ∀ x : E₃, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun s : ℝ => u t (x + s • EuclideanSpace.single i 1) j) 0 := by
  obtain ⟨D, _, hd, _⟩ := h.2.2.2.2.1
  exact fun x i j =>
    (hasDerivAt_component_line (hd t ht x) (EuclideanSpace.single i 1) j).differentiableAt

end ClockBarrier.Euler

namespace ClockBarrier.Geometry

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section
attribute [local instance 1100] IsSimpleModule.instIsNoetherian
attribute [-simp] Real.ringHom_apply

/-- Complete definition or proved helper: `ClockBarrier.Geometry.curlLinearMap`. -/
noncomputable def curlLinearMap : (E₃ →L[ℝ] E₃) →L[ℝ] E₃ :=
  ({ toFun := fun A =>
       !₂[A !₂[0, 1, 0] 2 - A !₂[0, 0, 1] 1,
          A !₂[0, 0, 1] 0 - A !₂[1, 0, 0] 2,
          A !₂[1, 0, 0] 1 - A !₂[0, 1, 0] 0]
     map_add' := by
       intros A B
       ext i
       fin_cases i <;> simp [sub_add_sub_comm]
     map_smul' := by
       intros c A
       ext i
       fin_cases i <;> simp [mul_sub] } : (E₃ →L[ℝ] E₃) →ₗ[ℝ] E₃).toContinuousLinearMap

end

end ClockBarrier.Geometry

namespace ClockBarrier.Euler

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

/-- Complete definition or proved helper: `ClockBarrier.Euler.axis_coherent_on`. -/
def axis_coherent_on (α : ℝ≥0) (T : ℝ) (u : ℝ → E₃ →ᵇ E₃) : Prop :=
  ∃ p : ℝ → E₃ → ℝ, ∃ h : classical_euler_on α T u p,
    (∀ t ∈ Ico 0 T, axisymmetric_no_swirl (u t)) ∧
    ∃ Φ : ℝ → E₃ → E₃,
      (∀ x, Φ 0 x = x) ∧
      (∀ x, ContinuousOn (fun t => Φ t x) (Ico 0 T)) ∧
      (∀ x, ∀ t ∈ Ico 0 T,
        HasDerivWithinAt (fun s => Φ s x) (u t (Φ t x)) (Ici t) t) ∧
      let J : ℝ → ℝ → ℝ := fun z t =>
        (fderiv ℝ (fun q : E₂ =>
          (!₂[Φ t !₂[q 0, 0, q 1] 0, Φ t !₂[q 0, 0, q 1] 2] : E₂))
          !₂[0, z]).toLinearMap.det
      ∃ L ℓ cr Cr cd Cd cF CF M Tail : {r : ℝ // 0 < r},
      ∃ b : ℝ → ℝ → ℤ → ℝ, ∃ BR : ℝ → ℝ,
        IntegrableOn BR (Ico 0 T) volume ∧
        (∀ t ∈ Ico 0 T, ∀ z : ℝ, ∀ a : E₃,
          ‖Φ t a - Φ t !₂[0, 0, z]‖ ≤ L.val → ‖a - !₂[0, 0, z]‖ < ℓ.val →
          cd.val * ‖(fderiv ℝ (Φ t) !₂[0, 0, z]) (a - !₂[0, 0, z])‖ ≤
            ‖Φ t a - Φ t !₂[0, 0, z]‖ ∧
          ‖Φ t a - Φ t !₂[0, 0, z]‖ ≤
            Cd.val * ‖(fderiv ℝ (Φ t) !₂[0, 0, z]) (a - !₂[0, 0, z])‖ ∧
          cr.val * (Real.sqrt ((a 0)^2 + (a 1)^2) / J z t) ≤
            Real.sqrt ((Φ t a 0)^2 + (Φ t a 1)^2) ∧
          Real.sqrt ((Φ t a 0)^2 + (Φ t a 1)^2) ≤
            Cr.val * (Real.sqrt ((a 0)^2 + (a 1)^2) / J z t) ∧
          cF.val * ‖fderiv ℝ (Φ t) !₂[0, 0, z]‖ ≤ ‖fderiv ℝ (Φ t) a‖ ∧
          ‖fderiv ℝ (Φ t) a‖ ≤ CF.val * ‖fderiv ℝ (Φ t) !₂[0, 0, z]‖) ∧
        (∀ t ∈ Ico 0 T, ∀ z : ℝ, ∀ j : {r : ℝ // 0 < r}, j.val = J z t →
          ∀ q : ℤ × ℤ,
          (∫ a in axisClockBlock (Φ t) j z L ℓ q.1 q.2,
            ‖vorticity (u 0) (h.cartesian_partials 0 ⟨le_rfl, h.1⟩) a‖) ≤
          (M.val * b t z q.2) *
            (((2 : ℝ) ^ q.1) ^ ((α : ℝ) + 2) * j.val ^ (3 * (α : ℝ) + 6) *
              ((2 : ℝ) ^ q.2) ^ ((α : ℝ) + 3))) ∧
        (∀ t ∈ Ico 0 T, ∀ z : ℝ, ∀ n : ℤ, 0 ≤ b t z n) ∧
        (∀ t ∈ Ico 0 T,
          (∀ z : ℝ, Summable (fun n : ℤ =>
            if (2 : ℝ) ^ n ≤ ℓ.val then ((2 : ℝ) ^ n) ^ (α : ℝ) * b t z n else 0)) ∧
          BddAbove (Set.range (fun z : ℝ => ∑' n : ℤ,
            if (2 : ℝ) ^ n ≤ ℓ.val then ((2 : ℝ) ^ n) ^ (α : ℝ) * b t z n else 0)) ∧
          sSup (Set.range (fun z : ℝ => ∑' n : ℤ,
            if (2 : ℝ) ^ n ≤ ℓ.val then
              ((2 : ℝ) ^ n) ^ (α : ℝ) * b t z n else 0)) < Tail.val) ∧
        ∀ t, ∀ ht : t ∈ Ico 0 T, ∀ z : ℝ,
          (∫ a in {a : E₃ | ℓ.val ≤ ‖a - !₂[0, 0, z]‖ ∧
              ‖Φ t a - Φ t !₂[0, 0, z]‖ ≤ L.val},
            Real.sqrt ((Φ t a 0)^2 + (Φ t a 1)^2) *
                |Φ t a 2 - Φ t !₂[0, 0, z] 2| / ‖Φ t a - Φ t !₂[0, 0, z]‖ ^ 5 *
              ‖vorticity (u t) (h.cartesian_partials t ht) (Φ t a)‖) ≤ BR t

end ClockBarrier.Euler

namespace ClockBarrier.Euler

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

section
attribute [local instance 1100] ConditionallyCompletePartialOrderSup.toSupSet

/-- Complete definition or proved helper: `ClockBarrier.Euler.general_coherent_on`. -/
def general_coherent_on (α : ℝ≥0) (T : ℝ) (u : ℝ → E₃ →ᵇ E₃) : Prop :=
  ∃ p : ℝ → E₃ → ℝ, ∃ h : classical_euler_on α T u p,
    (∀ t ∈ Ico 0 T, axisymmetric_no_swirl (u t)) ∧
    ∃ Φ : ℝ → E₃ → E₃,
      (∀ x, Φ 0 x = x) ∧
      (∀ x, ContinuousOn (fun t => Φ t x) (Ico 0 T)) ∧
      (∀ x, ∀ t ∈ Ico 0 T,
        HasDerivWithinAt (fun s => Φ s x) (u t (Φ t x)) (Ici t) t) ∧
      let F : ℝ → E₃ → E₃ →L[ℝ] E₃ := fun t a => fderiv ℝ (Φ t) a
      let σ : ℝ → E₃ → Fin 3 → ℝ := fun t a i => (F t a).toLinearMap.singularValues i
      let ω₀ : E₃ → E₃ := vorticity (u 0) (h.cartesian_partials 0 ⟨le_rfl, h.1⟩)
      ∃ V : ℝ → E₃ → E₃ ≃ₗᵢ[ℝ] E₃,
        (∀ t ∈ Ico 0 T, ∀ i j : Fin 3,
          Measurable (fun a : E₃ => V t a (EuclideanSpace.single j 1) i)) ∧
        (∀ t ∈ Ico 0 T, ∀ a : E₃, ∃ U : E₃ ≃ₗᵢ[ℝ] E₃, ∀ η : E₃,
          F t a (V t a η) = U !₂[σ t a 0 * η 0, σ t a 1 * η 1, σ t a 2 * η 2]) ∧
        ∃ L ℓ c₁ c₂ M Tail K : {r : ℝ // 0 < r},
        ∃ b : ℝ → E₃ → ℤ → ℝ, ∃ BF Bparallel BR : ℝ → ℝ,
          let E : ℝ → E₃ → (Fin 3 → ℤ) → Set E₃ := fun t aStar k =>
            {a | let η := (V t aStar).symm (a - aStar)
              (2 : ℝ) ^ (k 2) ≤ |η 2| ∧ |η 2| < 2 * (2 : ℝ) ^ (k 2) ∧
              (2 : ℝ) ^ (k 0) * σ t aStar 2 * (2 : ℝ) ^ (k 2) / σ t aStar 0 ≤ |η 0| ∧
              |η 0| < 2 * ((2 : ℝ) ^ (k 0) * σ t aStar 2 * (2 : ℝ) ^ (k 2) /
                σ t aStar 0) ∧
              (2 : ℝ) ^ (k 1) * σ t aStar 2 * (2 : ℝ) ^ (k 2) / σ t aStar 1 ≤ |η 1| ∧
              |η 1| < 2 * ((2 : ℝ) ^ (k 1) * σ t aStar 2 * (2 : ℝ) ^ (k 2) /
                σ t aStar 1)}
          let Ec : ℝ → E₃ → (Fin 3 → ℤ) → Set E₃ := fun t aStar k =>
            E t aStar k ∩ {a | ‖a - aStar‖ < ℓ.val} ∩
              {a | ‖Φ t a - Φ t aStar‖ ≤ L.val}
          let A : ℝ → E₃ → (Fin 3 → ℤ) → ℝ → Set E₂ := fun t aStar k s =>
            {q | aStar + V t aStar !₂[q 0, q 1, s] ∈ Ec t aStar k}
          let avg : ℝ → E₃ → (Fin 3 → ℤ) → ℝ → E₃ := fun t aStar k s =>
            if volume (A t aStar k s) = 0 then 0 else
              (volume (A t aStar k s)).toReal⁻¹ •
                ∫ q in A t aStar k s, ω₀ (aStar + V t aStar !₂[q 0, q 1, s])
          IntegrableOn BF (Ico 0 T) volume ∧
          IntegrableOn Bparallel (Ico 0 T) volume ∧
          IntegrableOn BR (Ico 0 T) volume ∧
          (∀ t ∈ Ico 0 T, 0 ≤ BF t ∧ 0 ≤ Bparallel t ∧ 0 ≤ BR t) ∧
          (∀ t ∈ Ico 0 T, ∀ aStar a : E₃, ‖Φ t a - Φ t aStar‖ ≤ L.val →
            c₁.val * ‖F t aStar (a - aStar)‖ ≤ ‖Φ t a - Φ t aStar‖ ∧
            ‖Φ t a - Φ t aStar‖ ≤ c₂.val * ‖F t aStar (a - aStar)‖) ∧
          (∀ t ∈ Ico 0 T,
            (⨆ aStar : E₃, ∑' k : Fin 3 → ℤ,
              ∫⁻ a in E t aStar k ∩ {a | ‖Φ t a - Φ t aStar‖ ≤ L.val},
                ENNReal.ofReal (‖(F t a - F t aStar) (ω₀ a)‖ /
                  ‖Φ t a - Φ t aStar‖ ^ 3)) ≤ ENNReal.ofReal (BF t)) ∧
          (∀ t ∈ Ico 0 T, ∀ aStar : E₃, ∀ k : Fin 3 → ℤ,
            (∫⁻ a in Ec t aStar k,
              ENNReal.ofReal (‖ω₀ a - avg t aStar k ((V t aStar).symm (a - aStar) 2)‖)) ≤
            ENNReal.ofReal ((M.val * b t aStar (k 2)) *
              (Real.sqrt (((2 : ℝ) ^ (k 0)) ^ 2 + ((2 : ℝ) ^ (k 1)) ^ 2) *
                σ t aStar 2 * (2 : ℝ) ^ (k 2) / σ t aStar 1) ^ (α : ℝ) *
              ((2 : ℝ) ^ (k 0) * (2 : ℝ) ^ (k 1) * (σ t aStar 2) ^ 2 *
                ((2 : ℝ) ^ (k 2)) ^ 3 / (σ t aStar 0 * σ t aStar 1)))) ∧
          (∀ t ∈ Ico 0 T, ∀ aStar : E₃, ∀ n : ℤ, 0 ≤ b t aStar n) ∧
          (∀ t ∈ Ico 0 T,
            (⨆ aStar : E₃, ∑' n : ℤ, if (2 : ℝ) ^ n ≤ ℓ.val then
              ENNReal.ofReal (b t aStar n * ((2 : ℝ) ^ n) ^ (α : ℝ)) else 0) ≤
                ENNReal.ofReal Tail.val) ∧
          (∀ t ∈ Ico 0 T,
            (⨆ aStar : E₃, ∑' k : Fin 3 → ℤ,
              ∫⁻ a in Ec t aStar k,
                ENNReal.ofReal (σ t aStar 0 *
                  ‖avg t aStar k ((V t aStar).symm (a - aStar) 2) - ω₀ aStar‖ /
                    ‖Φ t a - Φ t aStar‖ ^ 3)) ≤ ENNReal.ofReal (Bparallel t)) ∧
          (∀ t ∈ Ico 0 T,
            (⨆ aStar : E₃,
              ∫⁻ a in {a : E₃ | ℓ.val ≤ ‖a - aStar‖ ∧ ‖Φ t a - Φ t aStar‖ ≤ L.val},
                ENNReal.ofReal (σ t aStar 0 * ‖ω₀ a - ω₀ aStar‖ /
                  ‖Φ t a - Φ t aStar‖ ^ 3)) ≤ ENNReal.ofReal (BR t)) ∧
          ∀ t ∈ Ico 0 T, ∀ aStar : E₃, σ t aStar 0 / σ t aStar 1 ≤ K.val

end

end ClockBarrier.Euler

namespace ClockBarrier.Euler

/-- Challenge statement: `ClockBarrier.Euler.axis_clock_barrier`. -/
theorem axis_clock_barrier :
  ∀ {α : ℝ≥0} {T : ℝ} {u : ℝ → E₃ →ᵇ E₃}
    (_hα : (1 / 3 : ℝ) ≤ (α : ℝ)) (_hcoh : axis_coherent_on α T u)
    (_hreflection : ∀ t ∈ Ico 0 T, z_reflection_symmetric (u t))
    (_hmaximal : ∀ T' : ℝ, T < T' →
      ¬ ∃ v : ℝ → E₃ →ᵇ E₃,
        axis_coherent_on α T' v ∧ ∀ t ∈ Ico 0 T, v t = u t),
    ∃ c : ℝ, 0 < c ∧ ∀ Φ : ℝ → E₃ → E₃,
      (∀ x, Φ 0 x = x) →
      (∀ x, ContinuousOn (fun t => Φ t x) (Ico 0 T)) →
      (∀ x, ∀ t ∈ Ico 0 T,
        HasDerivWithinAt (fun s => Φ s x) (u t (Φ t x)) (Ici t) t) →
      ∀ z : ℝ, ∀ t ∈ Ico 0 T, ∃ j : ℝ,
        c ≤ j ∧ Tendsto (fun r : ℝ =>
          (fderiv ℝ (fun q : E₂ =>
            (!₂[Real.sqrt ((Φ t !₂[q 0, 0, q 1] 0)^2 + (Φ t !₂[q 0, 0, q 1] 1)^2),
              Φ t !₂[q 0, 0, q 1] 2] : E₂)) !₂[r, z]).toLinearMap.det)
          (𝓝[>] 0) (𝓝 j) := by
  sorry

end ClockBarrier.Euler

namespace ClockBarrier.Euler

/-- Challenge statement: `ClockBarrier.Euler.general_clock_continuation`. -/
theorem general_clock_continuation :
  ∀ {α : ℝ≥0} {T : ℝ} {u : ℝ → E₃ →ᵇ E₃},
    (1 / 3 : ℝ) ≤ (α : ℝ) → general_coherent_on α T u →
    ∃ T' : ℝ, T < T' ∧ ∃ v : ℝ → E₃ →ᵇ E₃, ∃ p : ℝ → E₃ → ℝ,
      classical_euler_on α T' v p ∧
      (∀ t ∈ Ico 0 T', axisymmetric_no_swirl (v t)) ∧
      ∀ t ∈ Ico 0 T, v t = u t := by
  sorry

end ClockBarrier.Euler

namespace ClockBarrier.Euler

section
attribute [local instance 1100] IsModuleTopology.toContinuousSMul

/-- Challenge statement: `ClockBarrier.Euler.smallest_singularValue_evolution`. -/
theorem smallest_singularValue_evolution
    {α : ℝ≥0} {T : ℝ} {u : ℝ → E₃ →ᵇ E₃} {p : ℝ → E₃ → ℝ}
    (h : classical_euler_on α T u p) {Φ : ℝ → E₃ → E₃}
    (hcont : ∀ x, ContinuousOn (fun t => Φ t x) (Ico 0 T))
    (hode : ∀ x, ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun s => Φ s x) (u t (Φ t x)) (Ici t) t)
    (hinit : ∀ x, Φ 0 x = x) (a : E₃) {t : ℝ} (ht : t ∈ Ico 0 T) :
    let F := fun s => fderiv ℝ (Φ s) a
    let ν := fun s => (F s).toLinearMap.singularValues 2
    let L := fderiv ℝ (u t) (Φ t a)
    let S := (1 / 2 : ℝ) • (L + L.adjoint)
    let G := {r : ℝ | ∃ e : E₃, ‖e‖ = 1 ∧
      F t ((F t).adjoint e) = ν t ^ 2 • e ∧ r = ⟪e, S e⟫_ℝ}
    IsLeast G (sInf G) ∧ HasDerivWithinAt ν (ν t * sInf G) (Ici t) t := by
  sorry

end

end ClockBarrier.Euler

namespace ClockBarrier.Euler

/-- Challenge statement: `ClockBarrier.Euler.general_driver_bound`. -/
theorem general_driver_bound :
  ∀ {α : ℝ≥0} {T : ℝ} {u : ℝ → E₃ →ᵇ E₃},
    (1 / 3 : ℝ) ≤ (α : ℝ) → general_coherent_on α T u →
    ∃ B : ℝ → ℝ, ∃ C : ℝ,
      IntegrableOn B (Ico 0 T) volume ∧
      (∀ t ∈ Ico 0 T, 0 < B t) ∧ 0 < C ∧
      ∀ Φ : ℝ → E₃ → E₃,
        (∀ x, Φ 0 x = x) →
        (∀ x, ContinuousOn (fun t => Φ t x) (Ico 0 T)) →
        (∀ x, ∀ t ∈ Ico 0 T,
          HasDerivWithinAt (fun s => Φ s x) (u t (Φ t x)) (Ici t) t) →
        ∀ a : E₃, ∀ t ∈ Ico 0 T,
          let F := fderiv ℝ (Φ t) a
          let ν := F.toLinearMap.singularValues 2
          let L := fderiv ℝ (u t) (Φ t a)
          let S := (1 / 2 : ℝ) • (L + L.adjoint)
          ∀ e : E₃, ‖e‖ = 1 → F (F.adjoint e) = ν ^ 2 • e →
            |⟪e, S e⟫_ℝ| ≤ B t + C * ν ^ ((3 * (α : ℝ) - 1) / 2) := by
  sorry

end ClockBarrier.Euler

/-- Challenge statement: `ClockBarrier.Euler.local_general_coherence`. -/
theorem ClockBarrier.Euler.local_general_coherence {α : ℝ≥0} {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 3) →ᵇ EuclideanSpace ℝ (Fin 3)} {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (h : ClockBarrier.Euler.classical_euler_on α T u p) (haxis : ClockBarrier.Euler.axisymmetric_no_swirl (u 0)) : ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ < T ∧ ClockBarrier.Euler.general_coherent_on α T₀ u := by
  sorry

/-- Challenge statement: `ClockBarrier.Euler.local_axis_coherence`. -/
theorem ClockBarrier.Euler.local_axis_coherence
    {α : ℝ≥0} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3) →ᵇ EuclideanSpace ℝ (Fin 3)}
    {p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : ClockBarrier.Euler.classical_euler_on α T u p)
    (haxis : ClockBarrier.Euler.axisymmetric_no_swirl (u 0))
    (hreflection : ClockBarrier.Euler.z_reflection_symmetric (u 0)) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ < T ∧
      ClockBarrier.Euler.axis_coherent_on α T₀ u := by
  sorry

namespace ClockBarrier.Analysis

/-- Challenge statement: `ClockBarrier.Analysis.exists_curl_holder_logarithmic_constant`. -/
theorem exists_curl_holder_logarithmic_constant :
  ∀ (α : ℝ≥0), 0 < α → α < 1 →
  ∃ C : ℝ≥0, 0 < C ∧
    ∀ (u : E₃ →ᵇ E₃) (D : E₃ →ᵇ (E₃ →L[ℝ] E₃)),
      (∀ x, HasFDerivAt (u : E₃ → E₃) (D x) x) →
      (∃ K : ℝ≥0, HolderWith K α (D : E₃ → E₃ →L[ℝ] E₃)) →
      MemLp (u : E₃ → E₃) 2 volume →
      (∀ x, LinearMap.trace ℝ E₃ (D x).toLinearMap = 0) →
      let ω : E₃ →ᵇ E₃ := Geometry.curlLinearMap.compLeftContinuousBounded E₃ D
      ∀ H : ℝ≥0, HolderWith H α (ω : E₃ → E₃) →
        HolderWith (C * H) α (D : E₃ → E₃ →L[ℝ] E₃) ∧
        ‖D‖ ≤ (C : ℝ) *
          (1 + (eLpNorm (u : E₃ → E₃) 2 volume).toReal +
            ‖ω‖ * Real.log (Real.exp 1 + (H : ℝ))) := by
  sorry

end ClockBarrier.Analysis

namespace ClockBarrier.Euler

/-- Challenge statement: `ClockBarrier.Euler.vorticity_holder_growth_and_bkm_bounds`. -/
theorem vorticity_holder_growth_and_bkm_bounds :
  ∀ (α : ℝ≥0), 0 < α → α < 1 →
  ∃ C : ℝ≥0, 0 < C ∧
    ∀ (T : ℝ) (u : ℝ → E₃ →ᵇ E₃) (p : ℝ → E₃ → ℝ)
      (h : classical_euler_on α T u p),
    ∃ D : ℝ → E₃ →ᵇ (E₃ →L[ℝ] E₃), ∃ W : ℝ → E₃ →ᵇ E₃,
      ContinuousOn D (Ico 0 T) ∧ ContinuousOn W (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, ∀ x, HasFDerivAt (u t : E₃ → E₃) (D t x) x) ∧
      (∀ t, ∀ ht : t ∈ Ico 0 T, ∀ x,
        W t x = vorticity (u t) (h.cartesian_partials t ht) x) ∧
      (∀ H₀ : ℝ≥0, HolderWith H₀ α (W 0 : E₃ → E₃) →
        ∀ t ∈ Ico 0 T,
          HolderWith (H₀ * ⟨Real.exp ((C : ℝ) * ∫ s in 0..t, ‖D s‖),
            (Real.exp_pos _).le⟩) α (W t : E₃ → E₃)) ∧
      (∀ t ∈ Ico 0 T,
        ‖W t‖ ≤ ‖W 0‖ * Real.exp (∫ s in 0..t, ‖D s‖)) ∧
      (IntegrableOn (fun t => ‖W t‖) (Ico 0 T) volume →
        ∃ M : ℝ≥0, 0 < M ∧ ∀ t ∈ Ico 0 T,
          ‖u t‖ ≤ M ∧ ‖D t‖ ≤ M ∧ ‖W t‖ ≤ M ∧
          HolderWith M α (D t : E₃ → E₃ →L[ℝ] E₃) ∧
          HolderWith M α (W t : E₃ → E₃) ∧
          (eLpNorm (u t : E₃ → E₃) 2 volume).toReal ≤ M) := by
  sorry

end ClockBarrier.Euler

namespace ClockBarrier.Euler

/-- Challenge statement: `ClockBarrier.Euler.uniform_local_classical_euler`. -/
theorem uniform_local_classical_euler :
  ∀ (α : ℝ≥0), 0 < α → α < 1 →
  ∀ M : ℝ≥0, ∃ τ : ℝ, 0 < τ ∧
    ∀ (u₀ : E₃ →ᵇ E₃) (D₀ : E₃ →ᵇ (E₃ →L[ℝ] E₃)),
      (∀ x, HasFDerivAt (u₀ : E₃ → E₃) (D₀ x) x) →
      ‖u₀‖ ≤ (M : ℝ) → ‖D₀‖ ≤ (M : ℝ) →
      HolderWith M α (D₀ : E₃ → E₃ →L[ℝ] E₃) →
      MemLp (u₀ : E₃ → E₃) 2 volume →
      (eLpNorm (u₀ : E₃ → E₃) 2 volume).toReal ≤ (M : ℝ) →
      (∀ x, LinearMap.trace ℝ E₃ (D₀ x).toLinearMap = 0) →
      ∃ v : ℝ → E₃ →ᵇ E₃, ∃ p : ℝ → E₃ → ℝ,
        classical_euler_on α τ v p ∧ v 0 = u₀ := by
  sorry

end ClockBarrier.Euler

end
