import Paper7.AlgebraTwoLayouts
import Paper7.AlgebraTwoSchedule

/-! Equation (8) for the actual arbitrary group products, including
fraction-field factors, an integral common output, and promise-only recovery. -/

namespace Paper7.TwoPrices
open Finset CopyCuts HeavyWords RouteBias TwoLayouts SixFactors
open scoped Classical BigOperators
variable {N k K u v:ℕ} {A B R L F T:Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Nonempty (Fin K)] [Fintype T] [CommRing R] [Field L] [Field F]
  {fit:6*k≤N} {x:Port N K→Word u A} {y:Port N K→Word v B} {m:Coordinates u v→ℕ}

def alphabet (A B:Type) {u v:ℕ}:Coordinates u v→Type:=Sum.elim (fun _=>A) (fun _=>B)
instance letters {q:Coordinates u v}:Fintype (alphabet A B q):=by cases q <;> dsimp [alphabet] <;> infer_instance
instance dec {q:Coordinates u v}:DecidableEq (alphabet A B q):=by cases q <;> dsimp [alphabet] <;> infer_instance

def ownerWord (x:Port N K→Word u A) (y:Port N K→Word v B) (q:Coordinates u v) (p:Port N K):alphabet A B q:=
  match q with
  | .inl i=>x p i
  | .inr j=>y p j

abbrev Local (x:Port N K→Word u A) (y:Port N K→Word v B) (L:Type):=GroupTerms.Local (alphabet A B) (ownerWord x y) L

variable (z:Choice fit x y m)

def unions (q:Coordinates u v):Finset (alphabet A B q):=match q with
  | .inl i=>z.left i
  | .inr j=>z.right j

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem colors:GroupTerms.cut (alphabet A B) (ownerWord x y) (unions z)=cut x y z.left z.right:=by
  funext q p;cases q <;> rfl

variable (root:Fin N) (hN:2≤N) (φ:R→+*L) (ψ:R→+*F) (inj:Function.Injective φ)
  (O:(Port N K→Bool)→R) (terms:T→Local x y L) (sum:∀a,φ (O a)=∑t,GroupTerms.value (alphabet A B) (ownerWord x y) (terms t) a)

private abbrev cutTerm (t:T):=GroupTerms.separate (alphabet A B) (ownerWord x y) (unions z) (terms t)

include sum in
omit [Nonempty A] [Nonempty B] in
private theorem equals (a:Port N K→Bool):φ (O a)=∑t,work _ (cutTerm z terms t) a:=by
  rw [sum];exact sum_congr rfl fun t _=>(GroupTerms.exact _ _ _ _ _).symm

include z hN inj sum in
omit [Nonempty A] [Nonempty B] in
theorem count (two:(2:F)=0) (accurate:∀a,ψ (O a)=(countCNF root a:F)):
    2^k≤∑t,2^(k-m (terms t).coordinate):=by
  apply SixFactors.count (SixPorts.source fit z.labels z.copies) (fun i=>(z.copies i).2) m _ root hN φ ψ inj O (cutTerm z terms) (equals z φ O terms sum) two accurate
  rw [colors];exact z.margin

include z hN inj sum in
omit [Nonempty A] [Nonempty B] in
theorem decision (accurate:∀a,countCNF root a≤1→ψ (O a)=(countCNF root a:F)):
    k.choose (k/2)≤∑t,2^(k-m (terms t).coordinate):=by
  apply SixFactors.decision (SixPorts.source fit z.labels z.copies) (fun i=>(z.copies i).2) m _ root hN φ ψ inj O (cutTerm z terms) (equals z φ O terms sum) accurate
  rw [colors];exact z.margin

theorem normalize (n k:ℕ) (d:T→ℕ) (cap:∀t,d t≤k) (cost:n≤∑t,2^(k-d t)):
    (n:ℚ)/2^k≤∑t,1/(2:ℚ)^(d t):=by
  have C:(n:ℚ)≤∑t,(2:ℚ)^(k-d t):=by exact_mod_cast cost
  calc
    _≤(∑t,(2:ℚ)^(k-d t))/2^k:=div_le_div_of_nonneg_right C (by positivity)
    _=_:=by
      rw [sum_div]
      apply sum_congr rfl
      intro t _
      have powers:(2:ℚ)^k=2^(k-d t)*2^(d t):=by rw [←pow_add,Nat.sub_add_cancel (cap t)]
      rw [powers];field_simp

theorem rank_one (k:ℕ) (d:T→ℕ) (cap:∀t,d t≤k) (cost:2^k≤∑t,2^(k-d t)):
    1≤∑t,1/(2:ℚ)^(d t):=by simpa using normalize (2^k) k d cap cost

theorem promise_one (k:ℕ) (d:T→ℕ) (cap:∀t,d t≤k) (cost:k.choose (k/2)≤∑t,2^(k-d t)):
    1/(k+1:ℚ)≤∑t,1/(2:ℚ)^(d t):=by
  apply LE.le.trans _ (normalize _ k d cap cost)
  have h:(2:ℚ)^k≤(k+1)*(k.choose (k/2):ℚ):=by exact_mod_cast DecisionMinor.middle k
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa [mul_comm] using h

#print axioms count
#print axioms decision
#print axioms rank_one
#print axioms promise_one
end Paper7.TwoPrices
