module

public import ClockBarrier

public section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace BoundedContinuousFunction
open ClockBarrier ClockBarrier.Euler ClockBarrier.Analysis
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

-- Exact defining equation: ClockBarrier.Euler.classical_euler_on
example (α : ℝ≥0) (T : ℝ)
    (u : ℝ → E₃ →ᵇ E₃) (p : ℝ → E₃ → ℝ) : (classical_euler_on α T u p) ↔
  (0 < T ∧ 0 < α ∧ α < 1 ∧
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
    LinearMap.trace ℝ E₃ (fderiv ℝ (u t) x).toLinearMap = 0) := by rfl

#print axioms ClockBarrier.Euler.classical_euler_on

-- Exact defining equation: ClockBarrier.Euler.axisymmetric_no_swirl
example (f : E₃ → E₃) : (axisymmetric_no_swirl f) ↔
  (∃ v w : ℝ → ℝ → ℝ, ∀ r : ℝ, 0 ≤ r → ∀ θ z : ℝ,
    f !₂[r * Real.cos θ, r * Real.sin θ, z] =
      !₂[v r z * Real.cos θ, v r z * Real.sin θ, w r z]) := by rfl

#print axioms ClockBarrier.Euler.axisymmetric_no_swirl

-- Exact defining equation: ClockBarrier.Euler.z_reflection_symmetric
example (f : E₃ → E₃) : (z_reflection_symmetric f) ↔
  (∀ x : E₃, f !₂[x 0, x 1, -x 2] = !₂[f x 0, f x 1, -f x 2]) := by rfl

#print axioms ClockBarrier.Euler.z_reflection_symmetric

-- Exact defining equation: ClockBarrier.Euler.axisDyadicBlock
example (J : {j : ℝ // 0 < j}) (z : ℝ) (k n : ℤ) : (axisDyadicBlock J z k n) =
  ({a | (2 : ℝ) ^ n ≤ |a 2 - z| ∧ |a 2 - z| < 2 * (2 : ℝ) ^ n ∧
    (2 : ℝ) ^ k * J.val ^ 3 * (2 : ℝ) ^ n ≤ Real.sqrt ((a 0)^2 + (a 1)^2) ∧
    Real.sqrt ((a 0)^2 + (a 1)^2) < 2 * ((2 : ℝ) ^ k * J.val ^ 3 * (2 : ℝ) ^ n)}) := by rfl

#print axioms ClockBarrier.Euler.axisDyadicBlock

-- Exact defining equation: ClockBarrier.Euler.axisClockBlock
example (Φ : E₃ → E₃) (J : {j : ℝ // 0 < j})
    (z : ℝ) (L ℓ : {r : ℝ // 0 < r}) (k n : ℤ) : (axisClockBlock Φ J z L ℓ k n) =
  (axisDyadicBlock J z k n ∩ {a | ‖a - !₂[0, 0, z]‖ ≤ ℓ.val} ∩
    {a | ‖Φ a - Φ !₂[0, 0, z]‖ ≤ L.val}) := by rfl

#print axioms ClockBarrier.Euler.axisClockBlock

-- Exact defining equation: ClockBarrier.Euler.vorticity
example (u : E₃ → E₃)
    (_hpartial : ∀ x : E₃, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun s : ℝ => u (x + s • EuclideanSpace.single i 1) j) 0)
    (x : E₃) : (vorticity u _hpartial x) =
  (let D := fun i j : Fin 3 =>
    deriv (fun s : ℝ => u (x + s • EuclideanSpace.single i 1) j) 0
  !₂[D 1 2 - D 2 1, D 2 0 - D 0 2, D 0 1 - D 1 0]) := by rfl

#print axioms ClockBarrier.Euler.vorticity

-- Exact defining equation: ClockBarrier.Euler.axis_coherent_on
example (α : ℝ≥0) (T : ℝ) (u : ℝ → E₃ →ᵇ E₃) : (axis_coherent_on α T u) ↔
  (∃ p : ℝ → E₃ → ℝ, ∃ h : classical_euler_on α T u p,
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
              ‖vorticity (u t) (h.cartesian_partials t ht) (Φ t a)‖) ≤ BR t) := by rfl

#print axioms ClockBarrier.Euler.axis_coherent_on

-- Exact defining equation: ClockBarrier.Euler.general_coherent_on
example (α : ℝ≥0) (T : ℝ) (u : ℝ → E₃ →ᵇ E₃) : (general_coherent_on α T u) ↔
  (∃ p : ℝ → E₃ → ℝ, ∃ h : classical_euler_on α T u p,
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
          ∀ t ∈ Ico 0 T, ∀ aStar : E₃, σ t aStar 0 / σ t aStar 1 ≤ K.val) := by rfl

#print axioms ClockBarrier.Euler.general_coherent_on

end
