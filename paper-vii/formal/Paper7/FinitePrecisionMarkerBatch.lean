import Paper7.FinitePrecisionMenuParity
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.ZMod.Basic

/-! The actual finite binary marker batch. Clause rows, variable rows,
and their paired subdivision-equality ports are specified by the
printed affine function on binary physical-slot words. -/

namespace Paper7.MarkerBatch

open Finset FinitePrecision
open scoped BigOperators

abbrev Bit := ZMod 2
abbrev Vec (a:ℕ) := Fin a→Bit
abbrev Pkt (a:ℕ) := Bit × Vec a
abbrev Batch (a:ℕ) := Vec a × Pkt a

variable {a:ℕ}

def encode (x:Fin (2^a)) (i:Fin a) : Bit := if x.val.testBit i then 1 else 0

theorem encode_injective : Function.Injective (encode (a:=a)) := by
  intro x y h
  apply Fin.ext;apply Nat.eq_of_testBit_eq;intro i
  by_cases lt:i<a
  · have e:=congrFun h ⟨i,lt⟩
    change (if x.val.testBit i then (1:Bit) else 0)=(if y.val.testBit i then 1 else 0) at e
    cases q:x.val.testBit i <;> cases r:y.val.testBit i <;> simp_all
  · have hx:x.val<2^i:=x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hy:y.val<2^i:=y.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hx,Nat.testBit_lt_two_pow hy]

def dot (b x:Vec a):Bit:=∑i,b i*x i
def u (x:Vec a):Pkt a:=(1,x)
def ell (x b:Vec a) (g:Pkt a):Bit:=(1+dot b x)*g.1+dot b g.2
def sign (g:Pkt a):Bit:=1-g.1
def indicator (p:Prop) [Decidable p]:ℕ:=if p then 1 else 0

theorem bit_cases (v:Bit) : v=0 ∨ v=1 := by
  have h:=ZMod.val_lt v
  have e:v.val=0 ∨ v.val=1:=by omega
  rcases e with h|h
  · left;apply ZMod.val_injective;exact h
  · right;apply ZMod.val_injective;exact h
theorem bit_double (v:Bit) : v+v=0 := by fin_cases v <;> decide

theorem dot_add_left (b c x:Vec a) : dot (b+c) x=dot b x+dot c x := by
  simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]

theorem dot_add_right (b x y:Vec a) : dot b (x+y)=dot b x+dot b y := by
  simp only [dot,Pi.add_apply,mul_add,sum_add_distrib]

theorem ell_shift (x b y:Vec a) (g:Pkt a) :
    ell x b (g+u y)=ell x b g+(1+dot b (x+y)) := by
  simp only [ell,u,Prod.fst_add,Prod.snd_add,dot_add_right];ring

theorem ell_own (x b:Vec a) (g:Pkt a) : ell x b (g+u x)=ell x b g+1 := by
  rw [ell_shift,dot_add_right,bit_double,add_zero]

theorem sign_shift (g:Pkt a) (y:Vec a) : sign (g+u y)=sign g+1 := by
  change 1-(g.1+1)=1-g.1+1
  rcases bit_cases g.1 with h|h <;> rw [h] <;> decide

theorem no_self (x:Vec a) (g:Pkt a) : g+u x≠g := by
  intro e
  have eq:=congrArg Prod.fst e
  change g.1+1=g.1 at eq
  exact one_ne_zero (add_eq_left.mp eq)

/-- In each pair exactly one physical row is the clause row. -/
theorem clause_partition (x b:Vec a) (g:Pkt a) :
    (ell x b g=0) ↔ ell x b (g+u x)≠0 := by
  rw [ell_own]
  rcases bit_cases (ell x b g) with h|h <;> rw [h] <;> decide

theorem columns_equal (x:Vec a) (g:Pkt a) : (g+u x)+u x=g := by
  apply Prod.ext
  · change (g.1+1)+1=g.1;rw [add_assoc,bit_double,add_zero]
  · funext i;change (g.2 i+x i)+x i=g.2 i;rw [add_assoc,bit_double,add_zero]

/-- The clause representative is the identity of the single fresh
ordinary unit variable and of its two-port equality subdivision. -/
def component (x b:Vec a) (g:Pkt a) : Pkt a := if ell x b g=0 then g else g+u x

theorem paired_component (x b:Vec a) (g:Pkt a) : component x b (g+u x)=component x b g := by
  rw [component,component,ell_own,columns_equal]
  have z:(1:Bit)+1=0:=by decide
  rcases bit_cases (ell x b g) with h|h <;> simp [h,z]

theorem component_is_clause (x b:Vec a) (g:Pkt a) : ell x b (component x b g)=0 := by
  rw [component]
  split
  next h=>exact h
  next h=>
    rw [ell_own,(bit_cases _).resolve_left h]
    decide

theorem bit_sum (v:Bit) : indicator (v=0)+indicator (v+1=0)=1 := by
  fin_cases v <;> decide

/-- Translation in any finite additive group balances a toggled bit. -/
theorem half {G:Type} [Fintype G] [AddGroup G] (f:G→Bit) (v:G) (tog:∀g,f (g+v)=f g+1) :
    2*(∑g,indicator (f g=0))=Fintype.card G := by
  have perm := Equiv.sum_comp (Equiv.addRight v) (fun g=>indicator (f g=0))
  change (∑g,indicator (f (g+v)=0))=∑g,indicator (f g=0) at perm
  calc
    _=(∑g,indicator (f g=0))+∑g,indicator (f (g+v)=0) := by rw [perm,two_mul]
    _=∑_g:G,1 := by
      rw [←sum_add_distrib]
      exact sum_congr rfl fun g _=>by rw [tog];exact bit_sum _
    _=_ := by simp

def axis (j:Fin a) (i:Fin a):Bit:=if i=j then 1 else 0

theorem axis_dot (j:Fin a) (x:Vec a) : dot (axis j) x=x j := by
  classical
  rw [dot,sum_eq_single j]
  · simp [axis]
  · intro k _ hk;simp [axis,hk]
  · simp

theorem dot_swap (b x:Vec a) : dot b x=dot x b := by
  apply sum_congr rfl;intro i _;exact mul_comm ..

theorem positive_bit {x y:Vec a} (diff:x≠y) : ∃i:Fin a,(x+y) i=1 := by
  by_contra! no
  apply diff;funext i
  have z : x i+y i=0 :=(bit_cases ((x+y) i)).resolve_right (no i)
  rcases bit_cases (x i) with h|h <;> rcases bit_cases (y i) with k|k <;> simp_all

theorem zero_after_one (v:Bit) : v+1=0 ↔ v=1 := by
  rcases bit_cases v with h|h <;> rw [h] <;> decide

theorem good_count {x y:Vec a} (diff:x≠y) :
    2*(∑b:Vec a,indicator (dot b (x+y)=1))=2^a := by
  obtain ⟨i,hi⟩:=positive_bit diff
  have h:=half (fun b:Vec a=>dot b (x+y)+1) (axis i) (fun b=>by dsimp only;rw [dot_add_left,axis_dot,hi])
  simpa only [zero_after_one,Fintype.card_fun,Fintype.card_fin,ZMod.card] using h

theorem clause_count (x b:Vec a) : (∑g:Pkt a,indicator (ell x b g=0))=2^a := by
  have h:=half (ell x b) (u x) (ell_own x b)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
  omega

#print axioms encode_injective
#print axioms paired_component
#print axioms good_count
#print axioms clause_count

end Paper7.MarkerBatch
