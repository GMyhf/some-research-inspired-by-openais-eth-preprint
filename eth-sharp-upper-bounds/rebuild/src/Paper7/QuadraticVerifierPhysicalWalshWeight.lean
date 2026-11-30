import Paper7.QuadraticVerifierPhysicalWalsh

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh

abbrev Power:=Option ℕ
def amount : Power→ℤ
  | none=>0
  | some e=>2^e
def advance : Gain→Power→Power
  | .zero,_=>none
  | .keep,w=>w
  | .twice,w=>w.map (·+1)
def digit (w : Power) (j : ℕ):Bool:=decide (w=some j)

theorem advanced (g : Gain) (w : Power):amount (advance g w)=amount w*g.value:=by
  cases g <;>cases w <;>simp [advance,amount,Gain.value,pow_succ]

theorem digit_step (g : Gain) (w : Power) (j : ℕ):digit (advance g w) j=
    (if g=.zero then false else if g=.twice then if j=0 then false else digit w (j-1) else digit w j):=by
  cases g <;>cases w <;>cases j <;>simp [advance,digit]

def limited (w : Power) (cap : ℕ):Prop:=∀e,w=some e→e≤cap
theorem advance_limit (g : Gain) (w : Power) (b : ℕ) (ok:limited w b):limited (advance g w) (b+1):=by
  cases g <;>cases w <;>simp [limited,advance] at * <;>omega

def conclude : (n : ℕ)→Poly n→Power→F × Power
  | 0,q,w=>(q.c,w)
  | n+1,q,w=>conclude n (next q) (advance (gain q) w)

theorem conclude_value (n : ℕ) (q : Poly n) (w : Power):
    phase (conclude n q w).1*amount (conclude n q w).2=amount w*gap q:=by
  induction n generalizing w with
  | zero=>simp [conclude,gap,Poly.eval,dot,bil,mul_comm]
  | succ n ih=>
    rw [conclude,ih,advanced,transfer q,mul_assoc]

theorem conclude_limit (n : ℕ) (q : Poly n) (w : Power) (b : ℕ) (ok:limited w b):limited (conclude n q w).2 (b+n):=by
  induction n generalizing w b with
  | zero=>simpa [conclude] using ok
  | succ n ih=>
    simpa only [conclude,show b+1+n=b+(n+1) by omega] using ih (next q) (advance (gain q) w) (b+1) (advance_limit _ _ _ ok)

def magnitude (width : ℕ) (f : ℕ→Bool):ℤ:=∑ i : Fin width,if f i.val then (2:ℤ)^i.val else 0
theorem magnitude_digits (w : Power) (b : ℕ) (ok:limited w b):magnitude (b+1) (digit w)=amount w:=by
  cases w with
  | none=>simp [magnitude,digit,amount]
  | some e=>
    let i:Fin (b+1):=⟨e,Nat.lt_succ_of_le (ok e rfl)⟩
    have term (j : Fin (b+1)):(if digit (some e) j.val then (2:ℤ)^j.val else 0)=(if i=j then 2^e else 0):=by
      by_cases eq:i=j
      · subst j;simp [digit,i]
      · have ne:e≠j.val:=fun h=>eq (Fin.ext h);simp [digit,eq,ne]
    simp only [magnitude,term,Finset.sum_ite_eq,Finset.mem_univ,if_true,amount]

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.conclude_value
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.magnitude_digits

