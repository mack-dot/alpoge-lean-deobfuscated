import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Basic

/-!
# Equivariant choice and extension of independence

Reading edition of MIT Project 11.

A symmetry transports a witness together with the data that specify it.
A stabilizer condition makes the transported witness independent of the
choice of symmetry.

Equivariance on one orbit requires no condition on the other orbits.
Global equivariance requires suitable values on the other orbits.
A fixed point of the output action supplies such values.

The independence argument uses the same transport principle. A coordinate
permutation first separates the supports. A second symmetry restores the
original pair of random variables and transports the independence witness.
-/

namespace RationalAbcReading.Lifts

section Transport

variable {G α X : Type*} [Group G] [MulAction G X]

-- Project 11 · P.M42538 · lines 30–37
-- Project 11 · P.M43316 · lines 41–46
-- Project 11 · P.M27786 · lines 21–26
/-- Transport a witness along a symmetry that carries the source data
to the target data. The action on the data can be given explicitly. -/
theorem transport_witness
    (move : G → α → α) (R : α → X → Prop)
    {a b : α} {x : X}
    (hx : R a x)
    (transport : ∀ g : G, R a x → R (move g a) (g • x))
    (conj' : ∃ g : G, move g a = b) :
    ∃ g : G, move g a = b ∧ R b (g • x) := by
  obtain ⟨g, hg⟩ := conj'
  refine ⟨g, hg, ?_⟩
  have h := transport g hx
  rw [hg] at h
  exact h

end Transport

section Orbit

variable {G α X : Type*} [Group G] [MulAction G α] [MulAction G X]

-- Project 11 · P.M42538 · lines 28–31
-- Project 11 · P.M43316 · lines 39–42
/-- A witness fixed by the stabilizer has a unique transported value
at each point of the orbit. -/
theorem orbit_value_unique
    {a₀ : α} {x₀ : X}
    (hfix : ∀ g : G, g • a₀ = a₀ → g • x₀ = x₀)
    {g k : G} (h : g • a₀ = k • a₀) :
    g • x₀ = k • x₀ := by
  have hs : (k⁻¹ * g) • a₀ = a₀ := by
    rw [mul_smul, h, inv_smul_smul]
  have hx := hfix (k⁻¹ * g) hs
  rw [mul_smul] at hx
  calc
    g • x₀ = k • (k⁻¹ • (g • x₀)) := (smul_inv_smul k (g • x₀)).symm
    _ = k • x₀ := congrArg (fun x : X => k • x) hx

-- Project 11 · P.M42538 · lines 27–31
-- Project 11 · P.M43316 · lines 35–42
/-- Extend a stabilizer-fixed witness over its orbit. Use `fallback`
outside the orbit. -/
theorem exists_orbit_map
    (a₀ : α) (x₀ : X) (fallback : α → X)
    (hfix : ∀ g : G, g • a₀ = a₀ → g • x₀ = x₀) :
    ∃ f : α → X,
      (∀ g : G, f (g • a₀) = g • x₀) ∧
      (∀ a : α, (¬ ∃ g : G, g • a₀ = a) → f a = fallback a) := by
  classical
  let f : α → X := fun a =>
    if h : ∃ g : G, g • a₀ = a then
      Classical.choose h • x₀
    else
      fallback a
  refine ⟨f, ?_, ?_⟩
  · intro g
    have h : ∃ k : G, k • a₀ = g • a₀ := ⟨g, rfl⟩
    dsimp only [f]
    rw [dite_eq_left h]
    exact orbit_value_unique hfix (Classical.choose_spec h)
  · intro a ha
    dsimp only [f]
    rw [dite_eq_right ha]

-- Project 11 · P.M42538 · lines 30–36
-- Project 11 · P.M43316 · lines 41–46
/-- The orbit formula implies equivariance at every point of the orbit. -/
theorem orbit_map_equivariant
    {a₀ : α} {x₀ : X} {f : α → X}
    (horbit : ∀ g : G, f (g • a₀) = g • x₀)
    {a : α} (ha : ∃ k : G, k • a₀ = a) (g : G) :
    f (g • a) = g • f a := by
  obtain ⟨k, rfl⟩ := ha
  rw [← mul_smul, horbit (g * k), horbit k, mul_smul]

-- Project 11 · P.M42538 · lines 28–37
-- Project 11 · P.M43316 · lines 39–46
/-- A globally fixed output gives an equivariant extension to all inputs. -/
theorem exists_equivariant_orbit_map
    (a₀ : α) (x₀ : X)
    (hfix : ∀ g : G, g • a₀ = a₀ → g • x₀ = x₀)
    (defaultValue : X) (hdefault : ∀ g : G, g • defaultValue = defaultValue) :
    ∃ f : α → X,
      (∀ (g : G) (a : α), f (g • a) = g • f a) ∧
      (∀ g : G, f (g • a₀) = g • x₀) := by
  obtain ⟨f, horbit, hout⟩ :=
    exists_orbit_map a₀ x₀ (fun _ => defaultValue) hfix
  refine ⟨f, ?_, horbit⟩
  intro g a
  by_cases ha : ∃ k : G, k • a₀ = a
  · exact orbit_map_equivariant horbit ha g
  · have hga : ¬ ∃ k : G, k • a₀ = g • a := by
      rintro ⟨k, hk⟩
      apply ha
      refine ⟨g⁻¹ * k, ?_⟩
      rw [mul_smul, hk, inv_smul_smul]
    rw [hout _ hga, hout _ ha, hdefault g]

-- Project 11 · P.M42538 · lines 12–20
-- Project 11 · P.M43316 · lines 20–28
/-- Equivariance at the generic draw gives the stabilizer condition. -/
theorem stabilizer_fixed_of_generic
    {Adm : Set α} {a₀ : α} {F : α → X}
    (ha₀ : a₀ ∈ Adm)
    (hF : ∀ g : G, g • a₀ ∈ Adm → F (g • a₀) = g • F a₀) :
    ∀ g : G, g • a₀ = a₀ → g • F a₀ = F a₀ := by
  intro g hg
  have hmem : g • a₀ ∈ Adm := hg.symm ▸ ha₀
  exact (hF g hmem).symm.trans (congrArg F hg)

-- Project 11 · P.M42538 · lines 25–37
-- Project 11 · P.M43316 · lines 33–46
/-- Extend the generic formula over the admissible orbit. Equivariance
holds at every admissible input, including moves outside the class. -/
theorem equivariant_extension_on
    (Adm : Set α) (a₀ : α) (F : α → X)
    (ha₀ : a₀ ∈ Adm)
    (conj' : ∀ a ∈ Adm, ∃ g : G, g • a₀ = a)
    (hF : ∀ g : G, g • a₀ ∈ Adm → F (g • a₀) = g • F a₀) :
    ∃ f : α → X,
      (∀ a ∈ Adm, ∀ g : G, f (g • a) = g • f a) ∧
      (∀ a ∈ Adm, f a = F a) := by
  obtain ⟨f, horbit, _⟩ :=
    exists_orbit_map a₀ (F a₀) F (stabilizer_fixed_of_generic ha₀ hF)
  refine ⟨f, ?_, ?_⟩
  · intro a ha g
    exact orbit_map_equivariant horbit (conj' a ha) g
  · intro a ha
    obtain ⟨g, rfl⟩ := conj' a ha
    exact (horbit g).trans (hF g ha).symm

-- Project 11 · P.M42538 · lines 25–37
-- Project 11 · P.M43316 · lines 33–46
/-- Extend the generic formula to a globally equivariant map.
The fixed output handles all orbits outside the admissible orbit. -/
theorem equivariant_extension
    (Adm : Set α) (a₀ : α) (F : α → X)
    (ha₀ : a₀ ∈ Adm)
    (conj' : ∀ a ∈ Adm, ∃ g : G, g • a₀ = a)
    (hF : ∀ g : G, g • a₀ ∈ Adm → F (g • a₀) = g • F a₀)
    (defaultValue : X) (hdefault : ∀ g : G, g • defaultValue = defaultValue) :
    ∃ f : α → X,
      (∀ (g : G) (a : α), f (g • a) = g • f a) ∧
      (∀ a ∈ Adm, f a = F a) := by
  obtain ⟨f, heqv, horbit⟩ :=
    exists_equivariant_orbit_map a₀ (F a₀)
      (stabilizer_fixed_of_generic ha₀ hF) defaultValue hdefault
  refine ⟨f, heqv, ?_⟩
  intro a ha
  obtain ⟨g, rfl⟩ := conj' a ha
  exact (horbit g).trans (hF g ha).symm

end Orbit

section Choice

variable {G α β X : Type*} [Group G] [MulAction G α] [MulAction G X]

-- Project 11 · P.M42538 · lines 27–37
-- Project 11 · P.M43316 · lines 35–46
/-- Choose an equivariant function of the observed input `index b`.
The formula may also use auxiliary data in `b`.

The generic witness must be fixed by the stabilizer of the observed
input. This permits the function to omit the auxiliary data. -/
theorem equivariant_choice
    (move : G → β → β) (index : β → α)
    (Adm : Set β) (b₀ : β) (F : β → X)
    (hindex : ∀ g : G, index (move g b₀) = g • index b₀)
    (hfix : ∀ g : G, g • index b₀ = index b₀ → g • F b₀ = F b₀)
    (conj' : ∀ b ∈ Adm, ∃ g : G, move g b₀ = b)
    (hF : ∀ g : G, move g b₀ ∈ Adm → g • F b₀ = F (move g b₀))
    (defaultValue : X) (hdefault : ∀ g : G, g • defaultValue = defaultValue) :
    ∃ f : α → X,
      (∀ (g : G) (a : α), f (g • a) = g • f a) ∧
      (∀ b ∈ Adm, f (index b) = F b) := by
  obtain ⟨f, heqv, horbit⟩ :=
    exists_equivariant_orbit_map (index b₀) (F b₀) hfix defaultValue hdefault
  have hbase : f (index b₀) = F b₀ := by
    simpa only [one_smul] using horbit (1 : G)
  refine ⟨f, heqv, ?_⟩
  intro b hb
  obtain ⟨g, hg, hw⟩ :=
    transport_witness move (fun c x => f (index c) = x) hbase
      (fun g h => by rw [hindex g, heqv g, h]) (conj' b hb)
  have hmem : move g b₀ ∈ Adm := hg.symm ▸ hb
  exact hw.trans ((hF g hmem).trans (congrArg F hg))

variable [MulAction G β]

-- Project 11 · P.M42538 · lines 12–20
-- Project 11 · P.M42538 · lines 25–37
/-- Choose a model from a generic draw. The conjugating symmetry fixes
the background variable `Z`. -/
theorem choose_model
    (Adm : Set α) (E₀ : α) (Z : β) (F : α → X)
    (hfix : ∀ g : G, g • E₀ = E₀ → g • F E₀ = F E₀)
    (conj' : ∀ E ∈ Adm, ∃ g : G, g • E₀ = E ∧ g • Z = Z)
    (hF : ∀ g : G, g • Z = Z → g • F E₀ = F (g • E₀))
    (defaultValue : X) (hdefault : ∀ g : G, g • defaultValue = defaultValue) :
    ∃ f : α → X,
      (∀ (g : G) (E : α), f (g • E) = g • f E) ∧
      (∀ E ∈ Adm, f E = F E) := by
  let move : G → α × β → α × β := fun g b => (g • b.1, g • b.2)
  let good : Set (α × β) := {b | b.1 ∈ Adm ∧ b.2 = Z}
  have hc : ∀ b ∈ good, ∃ g : G, move g (E₀, Z) = b := by
    rintro ⟨E, W⟩ ⟨hE, hW⟩
    obtain ⟨g, hg, hz⟩ := conj' E hE
    exact ⟨g, Prod.ext hg (hz.trans hW.symm)⟩
  obtain ⟨f, heqv, hf⟩ :=
    equivariant_choice move Prod.fst good (E₀, Z) (fun b => F b.1)
      (fun _ => rfl) hfix hc (fun g h => hF g h.2) defaultValue hdefault
  exact ⟨f, heqv, fun E hE => hf (E, Z) ⟨hE, rfl⟩⟩

-- Project 11 · P.M43316 · lines 13–28
-- Project 11 · P.M43316 · lines 33–46
/-- Choose the fourth term as a function of the first draw.
The formula can use both draws of an admissible pair. -/
theorem choose_fourth_term
    (Adm : Set (α × β)) (A₁ : α) (A₂ : β) (F : α → β → X)
    (hfix : ∀ g : G, g • A₁ = A₁ → g • F A₁ A₂ = F A₁ A₂)
    (conj' : ∀ E E₂, (E, E₂) ∈ Adm →
      ∃ g : G, g • A₁ = E ∧ g • A₂ = E₂)
    (hF : ∀ g : G, g • F A₁ A₂ = F (g • A₁) (g • A₂))
    (defaultValue : X) (hdefault : ∀ g : G, g • defaultValue = defaultValue) :
    ∃ f : α → X,
      (∀ (g : G) (E : α), f (g • E) = g • f E) ∧
      (∀ E E₂, (E, E₂) ∈ Adm → f E = F E E₂) := by
  let move : G → α × β → α × β := fun g b => (g • b.1, g • b.2)
  have hc : ∀ b ∈ Adm, ∃ g : G, move g (A₁, A₂) = b := by
    rintro ⟨E, E₂⟩ hE
    obtain ⟨g, hg₁, hg₂⟩ := conj' E E₂ hE
    exact ⟨g, Prod.ext hg₁ hg₂⟩
  obtain ⟨f, heqv, hf⟩ :=
    equivariant_choice move Prod.fst Adm (A₁, A₂) (fun b => F b.1 b.2)
      (fun _ => rfl) hfix hc (fun g _ => hF g) defaultValue hdefault
  exact ⟨f, heqv, fun E E₂ hE => hf (E, E₂) hE⟩

end Choice

section Independence

variable {G ι Ω Γ Δ Θ : Type*} [Group G]

-- Project 11 · P.M27786 · lines 9–13
/-- A random variable depends only on the coordinates in `I`. -/
def SupportedOn (I : Finset ι) (Y : (ι → Ω) → Γ) : Prop :=
  ∀ ω ω' : ι → Ω, (∀ i ∈ I, ω i = ω' i) → Y ω = Y ω'

-- Project 11 · P.M27786 · lines 10–13
/-- Two variables with a common support give a pair with that support. -/
theorem SupportedOn.pair
    {I : Finset ι} {Y : (ι → Ω) → Γ} {W : (ι → Ω) → Δ}
    (hY : SupportedOn I Y) (hW : SupportedOn I W) :
    SupportedOn I (fun ω => (Y ω, W ω)) := by
  intro ω ω' h
  exact Prod.ext (hY ω ω' h) (hW ω ω' h)

variable [MulAction G ((ι → Ω) → Γ)]
variable [MulAction G ((ι → Ω) → Δ)]
variable [MulAction G ((ι → Ω) → Θ)]

-- Project 11 · P.M27786 · lines 7–26
/-- Extend independence by separating finite supports and conjugating
the resulting pair back to `(T, Z)`.

The hypotheses isolate the probability-space facts. Disjoint supports
give independence, and simultaneous symmetries preserve independence. -/
theorem extend_independence
    (Indep : ((ι → Ω) → Θ × Γ) → ((ι → Ω) → Δ) → Prop)
    (T : (ι → Ω) → Γ) (Z : (ι → Ω) → Δ) (E : (ι → Ω) → Θ)
    (I J : Finset ι) (σ : G)
    (hT : SupportedOn I T) (hZ : SupportedOn I Z) (hE : SupportedOn I E)
    (hmove : ∀ Y : (ι → Ω) → Δ, SupportedOn I Y → SupportedOn J (σ • Y))
    (hdisj : Disjoint I J)
    (hsep : ∀ (U : (ι → Ω) → Θ × Γ) (V : (ι → Ω) → Δ),
      SupportedOn I U → SupportedOn J V → Disjoint I J → Indep U V)
    (hinv : ∀ (g : G) (U : (ι → Ω) → Θ) (V : (ι → Ω) → Γ)
      (W : (ι → Ω) → Δ),
      Indep (fun ω => (U ω, V ω)) W →
      Indep (fun ω => ((g • U) ω, (g • V) ω)) (g • W))
    (conj' : ∃ g : G, g • T = T ∧ g • (σ • Z) = Z) :
    ∃ g : G, g • T = T ∧ Indep (fun ω => ((g • E) ω, T ω)) Z := by
  have hσZ := hmove Z hZ
  have hbase := hsep _ _ (hE.pair hT) hσZ hdisj
  let move : G → (((ι → Ω) → Γ) × ((ι → Ω) → Δ)) →
      (((ι → Ω) → Γ) × ((ι → Ω) → Δ)) :=
    fun g b => (g • b.1, g • b.2)
  let R : (((ι → Ω) → Γ) × ((ι → Ω) → Δ)) → ((ι → Ω) → Θ) → Prop :=
    fun b U => Indep (fun ω => (U ω, b.1 ω)) b.2
  have hc : ∃ g : G, move g (T, σ • Z) = (T, Z) := by
    obtain ⟨g, hgT, hgZ⟩ := conj'
    exact ⟨g, Prod.ext hgT hgZ⟩
  obtain ⟨g, hg, hw⟩ :=
    transport_witness move R (a := (T, σ • Z)) (b := (T, Z))
      (x := E) hbase (fun g h => hinv g E T (σ • Z) h) hc
  exact ⟨g, congrArg Prod.fst hg, hw⟩

end Independence

end RationalAbcReading.Lifts
