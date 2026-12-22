module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

/-!
# A sharp gap test for a finite gauge plaquette

Four oriented links form a square. On each link the kinetic term is a
nonnegative rate times identity minus uniform averaging. A nonnegative
class potential depends on the product around the square. With at least
two prescribed zero classes, a fixed total budget is worst for the gap
when spread evenly off the prescribed zeros. The exact quadratic test
below characterizes decay in all convergent positive-time probes of this
model along all diverging cutoff paths. A separate two-mode example
explains why a universal observation schedule cannot replace those limits.

All spaces here are finite at each cutoff. This project addresses a
spectral question motivated by Yang–Mills, with no construction of
four-dimensional continuum gauge fields.
-/

@[expose] public noncomputable section
namespace Plaquette

variable {G : Type*}

/-- Arithmetic mean with respect to the uniform probability measure. -/
def avg [Fintype G] (f : G → ℝ) : ℝ := (∑ x, f x) / (Fintype.card G : ℝ)

/-- Uniform refresh generator with rate κ, plus a diagonal potential. -/
def ham [Fintype G] (κ : ℝ) (V f : G → ℝ) (x : G) : ℝ :=
  κ * (f x - avg f) + V x * f x

variable [Group G]

/-- A real function on the group that is constant on conjugacy classes. -/
def IsClass (f : G → ℝ) : Prop := ∀ a x, f (a * x * a⁻¹) = f x

/-- Gauge invariance under independent rotations at the four vertices. -/
def Invariant (F : G → G → G → G → ℝ) : Prop :=
  ∀ a b c d g h k l, F (a*g*b⁻¹) (b*h*c⁻¹) (c*k*d⁻¹) (d*l*a⁻¹) = F g h k l

variable [Fintype G]

/-- Sum of four single-link refresh terms and a potential evaluated on holonomy. -/
def fullHam (p q r s : ℝ) (V : G → ℝ) (F : G → G → G → G → ℝ) (g h k l : G) : ℝ :=
  p * (F g h k l - avg (fun x => F x h k l)) +
  q * (F g h k l - avg (fun x => F g x k l)) +
  r * (F g h k l - avg (fun x => F g h x l)) +
  s * (F g h k l - avg (fun x => F g h k x)) +
  V (g*h*k*l) * F g h k l

end Plaquette

namespace Plaquette
variable {G : Type*} [Group G] [Fintype G]

/-- Equality of the gauge-invariant and class-function eigenvalue sets. -/
theorem invariant_eigen_iff (p q r s : ℝ) (V : G → ℝ) (E : ℝ) :
    (∃ F : G → G → G → G → ℝ, F ≠ 0 ∧ Invariant F ∧
      ∀ g h k l, fullHam p q r s V F g h k l = E * F g h k l) ↔
    (∃ f : G → ℝ, f ≠ 0 ∧ IsClass f ∧ ∀ x, ham (p+q+r+s) V f x = E * f x) := by
  sorry

end Plaquette

namespace Plaquette
variable {G : Type*} [Fintype G] [Group G]

/-- An exact gap with upper edge κ in the class-function sector.
The ground state is normalized to have mean one. Every nonzero class
eigenfunction below κ is a multiple of this state, and κ is attained. -/
def Gap (κ : ℝ) (V : G → ℝ) (s : ℝ) : Prop :=
  0 < s ∧
  (∃ ψ : G → ℝ, IsClass ψ ∧ (∀ x, 0 < ψ x) ∧ avg ψ = 1 ∧
    (∀ x, ham κ V ψ x = (κ - s) * ψ x) ∧
    ∀ (E : ℝ) (f : G → ℝ), f ≠ 0 → IsClass f →
      (∀ x, ham κ V f x = E * f x) → E < κ →
        E = κ - s ∧ ∀ x, f x = avg f * ψ x) ∧
  ∃ f : G → ℝ, f ≠ 0 ∧ IsClass f ∧ ∀ x, ham κ V f x = κ * f x

variable {κ b s M : ℝ} {V W : G → ℝ}

/-- Exact increase of the gap, in units of a positive divided difference.
No restriction on the relative sizes of the potentials at individual sites. -/
theorem gap_identity (hk : 0 < κ) (hv : ∀ x, 0 ≤ V x) (hw : ∀ x, 0 ≤ W x)
    (gs : Gap κ V s) (gb : Gap κ W b) :
    (s-b) * (∑ x, 1 / ((b+V x)*(s+V x))) =
      (∑ x, (W x-V x) / (b+W x)^2) +
      ∑ x, (V x-W x)^2 / ((b+V x)*(b+W x)^2) := by
  sorry

/-- Among all nonnegative class potentials with the indicated zeros and
bounded sum, the flat potential off the zero set uniquely minimizes the gap.
Every claimed edge is an attained eigenvalue. -/
theorem plateau_minimum (hk : 0 < κ) (hM : 0 < M)
    (cw : IsClass W) (h1 : W 1 = 0) (hz : ∃ x : G, x ≠ 1 ∧ W x = 0)
    (flat : ∀ x, W x = 0 ∨ W x = M) :
    ∃ b : ℝ, Gap κ W b ∧ κ / (Fintype.card G : ℝ) ≤ b ∧ b ≤ κ ∧
      ∀ V : G → ℝ, IsClass V → (∀ x, 0 ≤ V x) → (∀ x, W x = 0 → V x = 0) →
        (∑ x, V x) ≤ (∑ x, W x) →
        ∃ s : ℝ, Gap κ V s ∧ b ≤ s ∧ (b = s ↔ V = W) := by
  sorry

/-- Number of individual group elements at zero potential, including all
members of each zero conjugacy class. The cardinality is cast to ℝ for the polynomial test. -/
def zeroCount {X : Type*} [Fintype X] (U : X → ℝ) : ℝ :=
  ∑ x, if U x = 0 then (1 : ℝ) else 0

/-- The exact gap of the reference potential solves a scalar quadratic.
At M = κ this gives the square-root law for the fraction of zeros. -/
theorem gap_polynomial (hM : 0 < M) (flat : ∀ x, W x = 0 ∨ W x = M)
    (h : Gap κ W b) :
    (Fintype.card G : ℝ) * (b^2+(M-κ)*b) = κ*M*zeroCount W := by
  sorry

end Plaquette

namespace YangMillsAudit.Transfer
open Finset Filter Topology Real

/-- One finite spectral sample. The number of modes can change with the cutoff. -/
structure Sample where
  modes : ℕ
  step : ℝ
  positive : 0 < step
  weight : Fin modes → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  energy : Fin modes → ℝ
  energy_nonneg : ∀ i, 0 ≤ energy i

/-- Excitation energy in physical units. -/
def rate (s : Sample) (i : Fin s.modes) : ℝ := s.energy i / s.step

/-- The correlator at integer time t. -/
def value (s : Sample) (t : ℕ) : ℝ :=
  ∑ i, s.weight i * exp (-(rate s i * t))

/-- Total spectral weight at physical energy at most r. -/
def mass (s : Sample) (r : ℝ) : ℝ :=
  ∑ i, if rate s i ≤ r then s.weight i else 0

variable {s : ℕ → Sample} {C : ℕ → ℝ} {δ : ℝ}

/-- Exact test for exponential decay of a pointwise limit at strictly
positive integer times. No control of the total weight at time zero, no
fixed bound on the number of modes, and no hard spectral cutoff are needed. -/
theorem decay_iff_escape
    (conv : ∀ t : ℕ, 0 < t → Tendsto (fun n => value (s n) t) atTop (𝓝 (C t)))
    (δ : ℝ) :
    (∀ t : ℕ, C (t+1) ≤ C 1 * exp (-(δ * t))) ↔
      ∀ r : ℝ, r < δ → Tendsto (fun n => mass (s n) r) atTop (𝓝 0) := by
  sorry

/-- For every diverging schedule fixed in advance, two strictly positive
modes can have the claimed fixed-time limit yet diverge after rescaling
along that schedule. In particular a failing prescribed schedule alone
does not refute the limiting decay bound. -/
theorem prescribed_schedule_obstruction (δ : ℝ) (hδ : 0 < δ)
    (T : ℕ → ℕ) (hT : Tendsto T atTop atTop) :
    ∃ s : ℕ → Sample,
      (∀ n, (s n).modes = 2) ∧
      Tendsto (fun n => (s n).step) atTop (𝓝 0) ∧
      (∀ n i, 0 < (s n).weight i ∧ 0 < rate (s n) i) ∧
      (∀ n, ∃ i, rate (s n) i = δ ∧ (s n).weight i = 1) ∧
      (∀ n, ∃ i, rate (s n) i = δ / 2 ∧ (s n).weight i = exp (-(δ / 4 * T n))) ∧
      (∀ t : ℕ, Tendsto (fun n => value (s n) t) atTop (𝓝 (exp (-(δ * t))))) ∧
      Tendsto (fun n => value (s n) (T n + 1) * exp (δ * T n)) atTop atTop := by
  sorry

end YangMillsAudit.Transfer

namespace YangMillsAudit.Transfer
open Filter Topology Real
variable {S : ℕ → ℕ → Sample} {L : ℕ → ℕ → ℝ} {δ : ℝ}

/-- One schedule suffices for a countable family, even with an arbitrary
diverging time cap and positive tolerances allowed to shrink with time.
The same index n selects the cutoff in every probe. -/
theorem common_schedule
    (conv : ∀ p t : ℕ, 0 < t → Tendsto (fun n => value (S p n) t) atTop (𝓝 (L p t)))
    (bound : ∀ p t : ℕ, L p (t+1) ≤ L p 1 * exp (-(δ * t)))
    {cap : ℕ → ℕ} (hcap : Tendsto cap atTop atTop)
    (slack : ℕ → ℕ → ℝ) (pos : ∀ p t, 0 < slack p t) :
    ∃ T : ℕ → ℕ, Monotone T ∧ Tendsto T atTop atTop ∧
      (∀ n, T n ≤ cap n) ∧ ∀ᶠ n in atTop, ∀ p ≤ T n,
        value (S p n) (T n + 1) * exp (δ * T n) ≤ L p 1 + slack p (T n) := by
  sorry

/-- A decay bound on every limiting probe is equivalent to a bound at
one common moving observation time per cutoff. The constants may vary
with the probe. No rate of convergence in the cutoff is assumed. -/
theorem decay_iff_common_schedule
    (conv : ∀ p t : ℕ, 0 < t → Tendsto (fun n => value (S p n) t) atTop (𝓝 (L p t)))
    (δ : ℝ) :
    (∀ p t : ℕ, L p (t+1) ≤ L p 1 * exp (-(δ * t))) ↔
      ∃ T : ℕ → ℕ, Tendsto T atTop atTop ∧ ∀ p, ∃ B : ℝ, ∀ᶠ n in atTop,
        value (S p n) (T n + 1) * exp (δ * T n) ≤ B := by
  sorry

end YangMillsAudit.Transfer

namespace Plaquette
open Filter Topology Real Finset YangMillsAudit.Transfer

variable {G : Type*} [Group G] [Fintype G]

/-- A two-valued reference potential. At least two conjugacy classes have
zero potential, one being the identity. The entire group may be at zero. -/
def Plateau (W : G → ℝ) (M : ℝ) : Prop :=
  IsClass W ∧ W 1 = 0 ∧ (∃ x : G, x ≠ 1 ∧ W x = 0) ∧
  0 < M ∧ ∀ x, W x = 0 ∨ W x = M

/-- A nonnegative class potential with the required zeros and total budget. -/
def Allowed (W V : G → ℝ) : Prop :=
  IsClass V ∧ (∀ x, 0 ≤ V x) ∧ (∀ x, W x = 0 → V x = 0) ∧
    (∑ x, V x) ≤ ∑ x, W x

/-- A real eigenlevel of the reduced Hamiltonian on class functions. -/
def Level (κ : ℝ) (V : G → ℝ) (E : ℝ) : Prop :=
  ∃ f : G → ℝ, f ≠ 0 ∧ IsClass f ∧ ∀ x, ham κ V f x = E * f x

/-- All lines of this sample are positive excitations above one actual
least eigenlevel of a single allowed potential. The nonnegative weights
are unrestricted, including the possibility of a single line. -/
def Compatible (κ a : ℝ) (W : G → ℝ) (S : Sample) : Prop :=
  S.step = a ∧ ∃ (V : G → ℝ) (E : ℝ), Allowed W V ∧ Level κ V E ∧
    (∀ F, Level κ V F → E ≤ F) ∧
    ∀ i, 0 < S.energy i ∧ Level κ V (E + S.energy i)

/-- The scalar budget test is necessary and sufficient for the stated
decay of every convergent positive-time probe along every diverging
cutoff path. No continuum Hamiltonian is presupposed. -/
theorem uniform_probe_criterion
    {K : ℕ → Type} [∀ n, Group (K n)] [∀ n, Fintype (K n)]
    (W : ∀ n, K n → ℝ) (κ a M : ℕ → ℝ)
    (hw : ∀ n, Plateau (W n) (M n)) (hk : ∀ n, 0 < κ n) (ha : ∀ n, 0 < a n)
    (δ : ℝ) (hδ : 0 < δ) :
    (∀ r : ℝ, 0 < r → r < δ → ∀ᶠ n in atTop,
      (Fintype.card (K n) : ℝ) * ((a n*r)^2+(M n-κ n)*(a n*r)) ≤
        κ n*M n*zeroCount (W n)) ↔
    ∀ (u : ℕ → ℕ), Tendsto u atTop atTop →
      ∀ (S : ℕ → Sample), (∀ n, Compatible (κ (u n)) (a (u n)) (W (u n)) (S n)) →
        ∀ C : ℕ → ℝ, (∀ t : ℕ, 0 < t → Tendsto (fun n => value (S n) t) atTop (𝓝 (C t))) →
          ∀ t : ℕ, C (t+1) ≤ C 1 * exp (-(δ*t)) := by
  sorry

end Plaquette
end

/-!
# Two scaling regimes for finite plaquettes

At index n put j = n+1. Take a fixed nontrivial finite group K and a
cyclic factor of order j^(2p). The potential is zero on the first factor
and one elsewhere. At total refresh rate one, the exact gap is j^(-p).
With spacing j^(-1), the physical gap stays one for p=1 and tends to zero
for p=2. The construction allows noncommutative K.
-/

@[expose] public noncomputable section
namespace Plaquette.Scaling
open Filter Topology

/-- Cyclic group of order (n+1)^d, in multiplicative notation. -/
abbrev Cyclic (n d : ℕ) := Multiplicative (Fin ((n+1)^d))

variable (K : Type*) (n d : ℕ)

/-- Unit potential away from K × {1}. -/
def potential (x : K × Cyclic n d) : ℝ := if x.2 = 1 then 0 else 1

variable [Group K] [Nontrivial K] [Fintype K]

/-- At spacing 1/(n+1), the two exact gaps in physical units differ
even though both gaps in lattice units tend to zero. -/
theorem scaled_gaps :
    (∃ b, Gap 1 (potential K n 2) b ∧ b / (1 / ((n : ℝ)+1)) = 1) ∧
    (∃ b, Gap 1 (potential K n 4) b ∧ b / (1 / ((n : ℝ)+1)) = 1 / ((n : ℝ)+1)) := by
  sorry

/-- The second family has a positive gap at every cutoff, but the
physical gaps converge to zero. -/
theorem collapse :
    ∃ b : ℕ → ℝ, (∀ m, Gap 1 (potential K m 4) (b m)) ∧
      Tendsto (fun m => b m / (1 / ((m : ℝ)+1))) atTop (𝓝 0) := by
  sorry

end Plaquette.Scaling
end
