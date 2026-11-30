import Paper7.FinitePrecisionDigitTrace
import Paper7.FinitePrecisionActiveWidths

/-! Full atomic input pins, exact restrictions, and the actual three-gate
per summand arithmetic circuit for a public shifted pairing. -/

namespace Paper7.FinitePrecision.AtomicPins

open Paper7.TreeDescent Paper7.HomogeneousCompilation
open scoped BigOperators

structure InputMap {I J:Type*} (side:I→ℕ) (out:J→ℕ) where
  point : Box side→Box out
  gate : ∀w i,WordGate side w (fun x=>((point x i).val:Word w))

variable {I J:Type*} {side:I→ℕ} {out:J→ℕ}

theorem restrictWord (e:InputMap side out) {w f} (a:WordGate out w f) :
    WordGate side w (fun x=>f (e.point x)) := by
  induction a with
  | input w i=>exact e.gate w i
  | constant w z=>exact .constant w z
  | add _ _ a b=>exact a.add b
  | sub _ _ a b=>exact a.sub b
  | mul _ _ a b=>exact a.mul b
  | reciprocal _ h a=>exact a.reciprocal (fun x=>h (e.point x))
  | project h _ a=>exact a.project h

theorem restrictPath (e:InputMap side out) {u w f} (a:PathGate out u w f) :
    PathGate side u w (fun x=>f (e.point x)) := by
  induction a with
  | input w i=>exact wordGate_path_zero (e.gate w i)
  | constant w z=>exact .constant w z
  | add _ _ a b=>exact a.add b
  | sub _ _ a b=>exact a.sub b
  | mul _ _ a b=>exact a.mul b
  | reciprocal _ h a=>exact a.reciprocal (fun x=>h (e.point x))
  | project h _ a=>exact a.project h
  | shift _ h a=>exact a.shift (fun x=>h (e.point x))

theorem restrictTerminal (e:InputMap side out) {p a f} (h:WordTerminal p a f) :
    WordTerminal p a (fun x=>f (e.point x)) := by
  obtain ⟨g,hg,eq⟩:=h
  exact ⟨_,restrictWord e hg,fun x=>eq (e.point x)⟩

abbrev Pin (r:ℕ) := Fin r ⊕ Fin r
abbrev sides (r P:ℕ) : Pin r→ℕ := fun _=>2^P
abbrev Pins (r P:ℕ) := Box (sides r P)

def count {r P} (s:Fin r→ℕ) (x:Pins r P) : ℕ :=
  ∑i,2^(s i)*(x (.inl i)).val*(x (.inr i)).val

def bit {r P} (s:Fin r→ℕ) (j:ℕ) (x:Pins r P) : ℤ := ((count s x).testBit j).toNat

def pairExpr {r} (s:Fin r→ℕ) : Expr ℤ (Pin r) :=
  sumExpr r (fun i=>.binary .mul (.binary .mul (.atom (.inr (2^(s i)))) (.atom (.inl (.inl i))))
    (.atom (.inl (.inr i))))

theorem pair_cost {r} (s:Fin r→ℕ) : (pairExpr s).compile.gates=3*r := by
  simp [pairExpr,Expr.compile_ops,sumExpr_ops,Expr.ops];omega

theorem pair_eval {r P} (s:Fin r→ℕ) (w:ℕ) (x:Pins r P) :
    (pairExpr s).compile.evalMap (Int.castRingHom (Word w)) (fun i=>(x i).val) ()=(count s x:Word w) := by
  rw [expr_compile,pairExpr,sumExpr_evalMap]
  simp [count,Expr.evalMap,Wire.evalMap,Op.eval]

theorem exprGate {K:Type} {s:K→ℕ} (w:ℕ) (e:Expr ℤ K) :
    WordGate s w (fun x=>e.evalMap (Int.castRingHom (Word w)) (fun i=>(x i).val)) := by
  induction e with
  | atom a=>cases a with
    | inl i=>exact .input w i
    | inr z=>exact .constant w z
  | binary o _ _ a b=>cases o with
    | add=>exact a.add b
    | mul=>exact a.mul b

theorem countGate {r P} (s:Fin r→ℕ) (w:ℕ) :
    WordGate (sides r P) w (fun x=>(count s x:Word w)) := by
  have e (x:Pins r P) := pair_eval s w x
  simp only [expr_compile] at e
  simpa only [←e] using exprGate (s:=sides r P) w (pairExpr s)

def residual {r} (s:Fin r→ℕ) (base:ℕ) := fun i=>s i-base

theorem factor_count {r P} (s:Fin r→ℕ) (base:ℕ) (h:∀i,base≤s i) (x:Pins r P) :
    count s x=2^base*count (residual s base) x := by
  rw [count,count,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Nat.add_sub_of_le (h i),pow_add]
  dsimp [residual]
  ring

theorem shifted_bit {r P} (s:Fin r→ℕ) (base j:ℕ) (h:∀i,base≤s i) (hj:base≤j) (x:Pins r P) :
    bit s j x=(((count (residual s base) x).testBit (j-base)).toNat:ℤ) := by
  rw [bit,factor_count s base h x,Nat.testBit_two_pow_mul]
  simp [hj]

def pinPoint {r P} (hp:0<P) (k:Fin r) (x:UnaryBox (2^P)) : Pins r P
  | .inl i=>if i=k then x () else ⟨0,by exact Nat.two_pow_pos _⟩
  | .inr i=>if i=k then ⟨1,Nat.one_lt_two_pow (Nat.ne_of_gt hp)⟩ else ⟨0,by exact Nat.two_pow_pos _⟩

def pinMap {r P} (hp:0<P) (k:Fin r) : InputMap (fun _:Unit=>2^P) (sides r P) where
  point:=pinPoint hp k
  gate:=by
    intro w i
    cases i with
    | inl i=>
      by_cases h:i=k
      · simpa only [pinPoint,if_pos h] using (WordGate.input (side:=fun _:Unit=>2^P) w ())
      · simpa only [pinPoint,if_neg h,Nat.cast_zero,Int.cast_zero] using
          (WordGate.constant (side:=fun _:Unit=>2^P) w 0)
    | inr i=>
      by_cases h:i=k
      · simpa only [pinPoint,if_pos h,Nat.cast_one,Int.cast_one] using
          (WordGate.constant (side:=fun _:Unit=>2^P) w 1)
      · simpa only [pinPoint,if_neg h,Nat.cast_zero,Int.cast_zero] using
          (WordGate.constant (side:=fun _:Unit=>2^P) w 0)

theorem pin_count {r P} (hp:0<P) (s:Fin r→ℕ) (k:Fin r) (x:UnaryBox (2^P)) :
    count s ((pinMap hp k).point x)=2^(s k)*(x ()).val := by
  rw [count,Finset.sum_eq_single k]
  · simp [pinMap,pinPoint]
  · intro i _ hi;simp [pinMap,pinPoint,hi]
  · simp

theorem pin_bit {r P} (hp:0<P) (s:Fin r→ℕ) (k:Fin r) (j:ℕ) (hj:s k≤j) (x:UnaryBox (2^P)) :
    bit s j ((pinMap hp k).point x)=digitTable (2^P) (j-s k) x := by
  rw [bit,pin_count,Nat.testBit_two_pow_mul];simp [hj,digitTable]

#print axioms restrictTerminal
#print axioms pair_cost
#print axioms countGate
#print axioms shifted_bit
#print axioms pin_bit

end Paper7.FinitePrecision.AtomicPins
