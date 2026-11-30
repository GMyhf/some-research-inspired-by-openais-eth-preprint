import Paper7.AlgebraSourceSampling
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases

/-! Finite counting for a true pair of live permissions in a four-vertex
Hamiltonian switch. Their paths' first or last forward arc and middle
backward arc account for a positive fraction of all samples for every
balanced physical coloring, even after deleting earlier switches. -/

namespace Paper7.MixedDraw
open Finset MainAverage
open scoped Classical BigOperators

variable {V:Type} [Fintype V] [DecidableEq V]

abbrev Arc (V:Type):=V×V
abbrev Draw (V:Type):=(Arc V×Arc V)×Bool

def blocked (U:Finset V) : Finset (Arc V) := (U×ˢ univ)∪(univ×ˢ U)
def available (U:Finset V) (S:Finset (Arc V)) := S \ blocked U

theorem mem_available (U:Finset V) (S:Finset (Arc V)) (e:Arc V) :
    e∈available U S ↔ e∈S ∧ e.1∉U ∧ e.2∉U := by simp [available,blocked,not_or]

theorem cost (U:Finset V) (S:Finset (Arc V)) :
    S.card≤(available U S).card+2*U.card*Fintype.card V := by
  have hh:=card_union_le (U×ˢ (univ:Finset V)) (univ×ˢ U)
  simp only [card_product,card_univ] at hh
  change (blocked U).card≤_ at hh
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (hh.trans_eq (by ring)) _)

def extend (U:Finset V) (e:Arc V) := insert e.1 (insert e.2 U)
def points (z:Draw V) (i:Fin 4) : V :=
  if i.val=0 then z.1.1.1 else if i.val=1 then z.1.1.2 else if i.val=2 then z.1.2.1 else z.1.2.2

def first (z:Draw V) := if z.2 then z.1.2 else z.1.1
def second (z:Draw V) : Arc V := (z.1.2.1,z.1.1.2)
def valid (U:Finset V) (z:Draw V) := Function.Injective (points z) ∧ ∀i,points z i∉U

def hit (C:Arc V→Bool) (U:Finset V) (z:Draw V) := valid U z ∧ C (first z)≠C (second z)

def colors (C:Arc V→Bool) (h:Bool) := univ.filter (fun e:Arc V=>e.1≠e.2 ∧ C e=h)

def select (C:Arc V→Bool) (e f:Arc V) : Draw V := ((e,f),!(C (f.1,e.2)))

theorem chosen (C:Arc V→Bool) (U:Finset V) (e f:Arc V)
    (red:e∈available U (colors C false))
    (blue:f∈available (extend U e) (colors C true)) : hit C U (select C e f) := by
  rw [mem_available] at red blue
  have er:=mem_filter.mp red.1 |>.2
  have fb:=mem_filter.mp blue.1 |>.2
  simp only [extend,mem_insert,not_or] at blue
  have ed:e.1≠e.2:=er.1
  have fd:f.1≠f.2:=fb.1
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [points,select,Fin.val_ofNat] at h ⊢ <;> grind
  · intro i;fin_cases i <;> norm_num [points,select,Fin.val_ofNat] <;> tauto
  · cases m:C (f.1,e.2) <;> simp [first,second,select,m,er.2,fb.2]

def Pair (C:Arc V→Bool) (U:Finset V) :=
  (e:↥(available U (colors C false))) × ↥(available (extend U e.val) (colors C true))
noncomputable instance (C:Arc V→Bool) (U:Finset V) : Fintype (Pair C U) :=
  inferInstanceAs (Fintype ((e:↥(available U (colors C false))) × ↥(available (extend U e.val) (colors C true))))

def favorable (C:Arc V→Bool) (U:Finset V) : Pair C U ↪ {z:Draw V //hit C U z} where
  toFun p:=⟨select C p.1.val p.2.val,chosen _ _ _ _ p.1.property p.2.property⟩
  inj' :=by
    rintro ⟨e,f⟩ ⟨g,h⟩ eq
    have a:e=g:=Subtype.ext (congrArg (fun z:{z:Draw V //hit C U z}=>z.val.1.1) eq)
    subst g
    exact congrArg (Sigma.mk e) (Subtype.ext (congrArg (fun z:{z:Draw V //hit C U z}=>z.val.1.2) eq))

theorem lower (C:Arc V→Bool) (U:Finset V) (t:ℕ)
    (red:t+2*(U.card+2)*Fintype.card V≤(colors C false).card)
    (blue:t+2*(U.card+2)*Fintype.card V≤(colors C true).card) :
    t^2≤Fintype.card {z:Draw V //hit C U z} := by
  classical
  have l:t≤(available U (colors C false)).card:=by
    have zz:=cost U (colors C false)
    have more:=Nat.mul_le_mul_right (Fintype.card V) (show 2*U.card≤2*(U.card+2) by omega)
    omega
  have rr (e:↥(available U (colors C false))):t≤(available (extend U e.val) (colors C true)).card:=by
    have z:=cost (extend U e.val) (colors C true)
    have ca:(extend U e.val).card≤U.card+2:=(card_insert_le ..).trans (Nat.add_le_add_right (card_insert_le ..) 1)
    have mo:=Nat.mul_le_mul_right (Fintype.card V) (Nat.mul_le_mul_left 2 ca)
    omega
  calc
    t^2≤(available U (colors C false)).card*t := by rw [pow_two];exact Nat.mul_le_mul_right _ l
    _=∑_e:↥(available U (colors C false)),t := by simp
    _≤∑e:↥(available U (colors C false)),(available (extend U e.val) (colors C true)).card := sum_le_sum fun e _=>rr e
    _=Fintype.card (Pair C U) := by simp [Pair]
    _≤_ := Fintype.card_le_of_embedding (favorable C U)

theorem density {N:ℕ} (C:Arc (Fin N)→Bool) (U:Finset (Fin N))
    (red:N*(N-1)≤20*(colors C false).card) (blue:N*(N-1)≤20*(colors C true).card)
    (small:1000*(U.card+2)≤N) :
    Fintype.card (Draw (Fin N))≤8192*Fintype.card {z:Draw (Fin N) //hit C U z} := by
  classical
  let t:=(N*N+63)/64
  have target (i:Bool) (h:N*(N-1)≤20*(colors C i).card) :
      t+2*(U.card+2)*N≤(colors C i).card := by
    have sz:1000*(U.card+2)*N≤N*N:=Nat.mul_le_mul_right _ small
    have forbid:500*(2*(U.card+2)*N)≤N*N:=(by ring_nf at sz ⊢;exact sz)
    have m:N*(N-1)+N=N*N:=by rw [←Nat.mul_succ,show (N-1).succ=N by omega]
    have tt:64*t≤N*N+63:=Nat.mul_div_le _ _
    have nn:2000≤N:=by omega
    have n2:=Nat.mul_le_mul_right N nn
    omega
  have h:=lower C U t (by simpa using target false red) (by simpa using target true blue)
  have cover:N*N≤64*t:=by dsimp [t];omega
  have sq:=Nat.mul_le_mul cover cover
  simp only [Draw,Arc,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_two] at h ⊢
  nlinarith only [sq,h]

#print axioms chosen
#print axioms lower
#print axioms density
end Paper7.MixedDraw
