import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Choose.Basic

/-! Source-side types from paper/powered_binomial.tex (SHA256
38166950fecce8d9afc4cf04ac5b90129f98b7d44bfe3f4750b2544256a2e0af).
No imports from the proof project. The comparison module is kept separate. -/
open Filter
open scoped BigOperators Topology
namespace ManuscriptGlasby

noncomputable def numerator (a l : ℝ) (n r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (r+1), (n.choose i : ℝ)^l * a^(l*(i:ℝ))
noncomputable def G (a l : ℝ) (n r : ℕ) : ℝ := numerator a l n r / numerator a l r r
noncomputable def M (a l : ℝ) (n : ℕ) : ℝ := sSup (G a l n '' Set.Icc 0 n)
def Maximizes (a l : ℝ) (n r : ℕ) : Prop := r ≤ n ∧ ∀ i ≤ n, G a l n i ≤ G a l n r

noncomputable def rho (a : ℝ) := a/(1+2*a)
noncomputable def B (a : ℝ) := (1+2*a)/(1+a)
noncomputable def variance (a l : ℝ) := rho a*(1-rho a)/l
noncomputable def D (a l : ℝ) := (1+a)^l-1
noncomputable def C (a l : ℝ) :=
  Real.sqrt l / Real.sqrt (2*Real.pi) *
     (a^((l-2)/2) * (1+a)^(1-l/2) * (1+2*a)^((l+1)/2) / D a l)
noncomputable def delta (a l : ℝ) := rho a/2-(1-rho a)/(2*l)+1/D a l
noncomputable def mu (a l : ℝ) := rho a*(l-1)/(2*l)+1/D a l
noncomputable def leading (a l : ℝ) (n : ℕ) := C a l/Real.sqrt n*(B a)^(l*(n:ℝ))
noncomputable def citedLeading (a l : ℝ) (n : ℕ) :=
  Real.sqrt l / Real.sqrt (2*Real.pi*n) *
    (Real.sqrt (1+2*a)*(1+a)*a^((l-2)/2)/D a l) * (B a)^(l*((n:ℝ)+1/2))

def Maximum (a l : ℝ) : Prop :=
  (∃ K ≥ 0, ∀ᶠ n : ℕ in atTop, ∃ e : ℝ, |e| ≤ K/(n:ℝ) ∧ M a l n = leading a l n*(1+e)) ∧
  (∃ K ≥ 0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, Maximizes a l n r →
       |(r:ℝ)-rho a*(n:ℝ)-delta a l| ≤ 1/2+K/(n:ℝ)) ∧
  (∀ n : ℕ, 0 < n → leading a l n = citedLeading a l n)

noncomputable def T (a l : ℝ) (n : ℕ) := ∑ r ∈ Finset.range (n+1), G a l n r
noncomputable def mass (a l : ℝ) (n : ℕ) (r : ℤ) :=
  if 0 ≤ r ∧ r ≤ n then G a l n r.toNat / T a l n else 0
noncomputable def coord (a : ℝ) (n : ℕ) (r : ℤ) := ((r:ℝ)-rho a*n)/Real.sqrt n
noncomputable def phi (a l z : ℝ) := Real.exp (-z^2/(2*variance a l))/Real.sqrt (2*Real.pi*variance a l)
noncomputable def expectation (a l : ℝ) (n : ℕ) (f : ℤ → ℝ) :=
  ∑ r ∈ Finset.range (n+1), f (r:ℤ)*mass a l n r
noncomputable def mean (a l : ℝ) (n : ℕ) := expectation a l n fun r => (r:ℝ)
noncomputable def var (a l : ℝ) (n : ℕ) := expectation a l n fun r => ((r:ℝ)-mean a l n)^2

def Distribution (a l : ℝ) : Prop :=
  (∀ n, (∀ r : ℤ, 0 ≤ mass a l n r) ∧ (∑' r : ℤ, mass a l n r)=1) ∧
  Tendsto (fun n : ℕ => T a l n / (C a l*Real.sqrt (2*Real.pi*variance a l)*(B a)^(l*(n:ℝ)))) atTop (𝓝 1) ∧
  Tendsto (fun n : ℕ => ⨆ r : ℤ, |Real.sqrt n*mass a l n r-phi a l (coord a n r)|) atTop (𝓝 0) ∧
  (∀ q : ℝ, 0 < q → Tendsto (fun n : ℕ => expectation a l n fun r => |coord a n r|^q) atTop
    (𝓝 (∫ z : ℝ, |z|^q*phi a l z))) ∧
  Tendsto (fun n : ℕ => mean a l n-rho a*n) atTop (𝓝 (mu a l)) ∧
  Tendsto (fun n : ℕ => var a l n/(n:ℝ)) atTop (𝓝 (variance a l))

noncomputable def K (l p : ℝ) :=
  let v := p*(1-p)
  1/2 + (l*(1-10*v)-(1+2*v)/l)/(24*v)

def FullSum (l p : ℝ) : Prop :=
  ∃ K₀ ≥ 0, ∀ᶠ N : ℕ in atTop, ∃ E : ℝ, |E| ≤ K₀/(N:ℝ)^2 ∧
    (∑ i ∈ Finset.range (N+1), ((N.choose i : ℝ)*p^i*(1-p)^(N-i))^l) =
      (2*Real.pi*N*(p*(1-p)))^(-(l-1)/2)/Real.sqrt l*(1+K l p/N+E)

noncomputable def q (a l t : ℝ) := (t/(a*(1-t)))^l
noncomputable def E1 (a l t : ℝ) := -l*((q a l t)^2/t+q a l t/(1-t))/(1-q a l t)^2
noncomputable def H (a l t : ℝ) := let p := a/(1+a)
  l/12*(1-1/(t*(1-t))) + E1 a l t - K l p/t
def Endpoint (a l lo hi : ℝ) : Prop :=
  ∃ K₀ ≥ 0, ∀ n r : ℕ, 0 < n →
    lo ≤ (r:ℝ)/n → (r:ℝ)/n ≤ hi →
    ∃ E : ℝ, |E| ≤ K₀/(n:ℝ)^2 ∧
      (∑ i ∈ Finset.range (r+1), ((n.choose i : ℝ)*a^i)^l) =
        ((n.choose r : ℝ)*a^r)^l / (1-q a l ((r:ℝ)/n)) *
          (1+E1 a l ((r:ℝ)/n)/n+E)

def Lattice (a l : ℝ) : Prop :=
  ∃ K₀ ≥ 0, ∀ᶠ n : ℕ in atTop, ∃ E : ℝ, |E| ≤ K₀/(n:ℝ)^2 ∧
    let d := Metric.infDist (rho a*n+delta a l) (Set.range (Int.cast : ℤ → ℝ))
    M a l n = leading a l n *
      (1+(H a l (rho a)+((delta a l)^2-d^2)/(2*variance a l))/n+E)

def Square (a : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ r : ℕ, 0 < r → r < n →
    G a 2 n (r-1)*G a 2 n (r+1) < (G a 2 n r)^2

def ExampleRow : Prop :=
  G 1 2 5 0=1 ∧ G 1 2 5 1=13 ∧ G 1 2 5 2=21 ∧ G 1 2 5 3=113/10 ∧
  G 1 2 5 4=251/70 ∧ G 1 2 5 5=1 ∧ (∀ r≤5, G 1 2 5 r ≤ 21) ∧
  (∀ r≤5, G 1 2 5 r=21 ↔ r=2)

def IntegerLocation (a l : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, Maximizes a l n r →
    |(r:ℤ)-⌊rho a*n+((a:ℝ)+2)/(2*(a:ℝ)+1)⌋| ≤ 1

def Tie (a : ℝ) : Prop :=
  (G a 2 5 1-G a 2 5 2 = (3*a^2*(1-8*a^2-25*a^4))/((1+a^2)*(1+4*a^2+a^4))) ∧
  (a^2 = (Real.sqrt 41-4)/25 → ∀ r≤5, Maximizes a 2 5 r ↔ r=1 ∨ r=2)

end ManuscriptGlasby
