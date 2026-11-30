import Paper7.AlgebraPermissionAtomicSharp
import Paper7.AlgebraPermissionAtomicCode

/-! Pathwise version of the sharp high-bit gate. Keep the *actual* exponent
of each quotient on each predecessor path, including arithmetic fan-in. -/
namespace Paper7.AtomicPaths
open AtomicProgram AtomicLiterals AtomicSharp AtomicCode FinitePrecision
variable {I:Type} [DecidableEq I] {w:I→ℕ} {c p:ℕ} {L:List ℕ} {D:Set (Cube w)}

def units (n:ℕ):List ℕ:=List.replicate n 1
theorem units_plus (a b:ℕ):units (a+b)=units a++units b:=List.replicate_add ..
theorem units_sum (n:ℕ):(units n).sum=n:=by simp [units]

theorem pad {a b:ℕ} {f:Cube w→Word p} (le:a≤b) (start:Build w c D (units a) p f):
    Build w c D (units b) p f:=by
  induction le with
  | refl=>exact start
  | step _ ih=>exact ih.keep 1

theorem spend (k:ℕ) (f:Cube w→ℕ) (source:Ready c D L (fun x=>2^k*f x)):
    Ready c D (units k++L) f:=by
  induction k generalizing L with
  | zero=>simpa [units] using source
  | succ k ih=>
    have first:Ready c D (1::L) (fun x=>2^k*f x):=by simpa using phase source 1
    have out:=ih first
    have eq_:units (k+1)++L=units k++(1::L):=by rw [units_plus,List.append_assoc];rfl
    simpa only [eq_] using out

inductive Wire (w:I→ℕ):ℕ→Type
  | atom (i:I) (hp:0<w i):Wire w (w i)
  | lit (p:ℕ) (hp:0<p) (z:Word p):Wire w p
  | binary {p} (op:Op):Wire w p→Wire w p→Wire w p
  | reciprocal {p}:Wire w p→Wire w p
  | resize {p} (q:ℕ) (hp:0<q):Wire w p→Wire w q
  | quotient (p k:ℕ) (hp:0<p):Wire w (k+p)→Wire w p

namespace Wire
def eval : {p:ℕ}→Wire w p→Cube w→Word p
  | _,.atom i _,x=>native w i x
  | _,.lit _ _ z,_=>z
  | _,.binary op a b,x=>op.apply (eval a x) (eval b x)
  | _,.reciprocal a,x=>(eval a x)⁻¹
  | _,.resize _ _ a,x=>((eval a x).val:ℕ)
  | _,.quotient p k _ a,x=>publicShift p k (eval a x)

def safe : {p:ℕ}→Wire w p→Prop
  | _,.atom ..|_,.lit ..=>True
  | _,.binary _ a b=>safe a ∧ safe b
  | _,.reciprocal a=>safe a ∧ ∀x,eval a x*(eval a x)⁻¹=1
  | _,.resize _ _ a=>safe a
  | _,.quotient _ k _ a=>safe a ∧ ∀x,2^k∣(eval a x).val

def depth : {p:ℕ}→Wire w p→ℕ
  | _,.atom ..|_,.lit ..=>0
  | _,.binary _ a b=>max (depth a) (depth b)
  | _,.reciprocal a|_,.resize _ _ a=>depth a
  | _,.quotient _ k _ a=>k+depth a

def critical : {p:ℕ}→Wire w p→List ℕ
  | _,.atom ..|_,.lit ..=>[]
  | _,.binary _ a b=>if depth a≤depth b then critical b else critical a
  | _,.reciprocal a|_,.resize _ _ a=>critical a
  | _,.quotient _ k _ a=>k::critical a

omit [DecidableEq I] in
theorem critical_cost (g:Wire w p):g.critical.sum=g.depth:=by
  induction g with
  | atom|lit=>rfl
  | binary _ a b ia ib=>
    by_cases h:a.depth≤b.depth
    · simp only [critical,depth,if_pos h,ib,max_eq_right h]
    · simp only [critical,depth,if_neg h,ia,max_eq_left (Nat.le_of_not_ge h)]
  | reciprocal _ h|resize _ _ _ h=>exact h
  | quotient _ _ _ _ h=>simp [critical,depth,h]

theorem program (g:Wire w p) (ok:g.safe):Build w 0 Set.univ (units g.depth) p g.eval:=by
  induction g with
  | atom i hp=>exact .atom _ _ i hp
  | lit p hp z=>exact .const _ _ p hp z
  | binary op a b ia ib=>
    have left:=pad (le_max_left a.depth b.depth) (ia ok.1)
    have right:=pad (le_max_right a.depth b.depth) (ib ok.2)
    cases op with
    | add=>exact left.add right
    | sub=>exact left.sub right
    | mul=>exact left.mul right
  | reciprocal a ih=>exact (ih ok.1).inv (fun x _=>ok.2 x)
  | resize q hp a ih=>exact (ih ok).resize q hp
  | quotient p k hp a ih=>
    let u (x:Cube w):=(a.eval x).val/2^k
    have scale_:Ready 0 Set.univ (units a.depth) (fun x=>2^k*u x):=by
      intro q hq
      exact ((ih ok.1).resize q hq).agree (fun x _=>congrArg Nat.cast (Nat.mul_div_cancel' (ok.2 x)).symm)
    have execute:=spend k u scale_ p hp
    simpa only [depth,units_plus,eval,publicShift,u] using execute

theorem highest_path (g:Wire w p) (ok:g.safe) (i:I) (hp:0<p) (native_:0<w i)
    (out:∀x:Cube w,g.eval x=((AtomicSpan.flag {top i native_} x).toNat:Word p)):
    w i-1≤g.critical.sum:=by
  have ready:Ready 0 Set.univ (units g.depth) (fun x=>(AtomicSpan.flag {top i native_} x).toNat):=by
    intro q hq
    apply ((program g ok).resize q hq).agree
    intro x _
    dsimp only
    rw [out,ZMod.val_natCast_of_lt (by
      have two:2≤2^p:=Nat.pow_le_pow_right (by decide:0<2) (show 1≤p by omega)
      cases AtomicSpan.flag {top i native_} x <;> simp
      all_goals omega)]
  simpa [critical_cost,units_sum] using (highest i native_).mp ready

end Wire
#print axioms Wire.program
#print axioms Wire.highest_path
end Paper7.AtomicPaths
