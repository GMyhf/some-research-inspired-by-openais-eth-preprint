import Paper7.AlgebraSeatedNetwork

/-! At either common extreme and for every coordinate, exactly one
word coordinate is fixed to prescribe the row's group. The remaining
word, all other coordinates and every chosen packet copy remain free. -/

namespace Paper7.SourceSeats

open Finset

variable {a r b:ℕ}

abbrev Seeds (d:Fin a) (r b:ℕ) := ({i:Fin a // i≠d}→Fin r) × Word a r × Fin b

def edgeWord (d:Fin a) (g:Fin r) (u:{i:Fin a // i≠d}→Fin r) : Word a r :=
  (Equiv.funSplitAt d (Fin r)).symm (g,u)

theorem edge_group (d:Fin a) (g:Fin r) (u:{i:Fin a // i≠d}→Fin r) : edgeWord d g u d=g :=
  congrArg Prod.fst ((Equiv.funSplitAt d (Fin r)).apply_symm_apply (g,u))

def edgePage (d:Fin a) (g:Fin r) (x:Slot a) (u:Seeds d r b) : Page a r b :=
  (turn x (edgeWord d g u.1,u.2.1),(u.2.2,0))

theorem edge_member (d:Fin a) (g:Fin r) (x:Slot a) (u:Seeds d r b) :
    (cell (edgePage d g x u,x)).1 d=g := by
  change (turn x (turn x (edgeWord d g u.1,u.2.1))).1 d=g
  rw [turn_turn];exact edge_group .. 

theorem edge_injective (d:Fin a) (g:Fin r) (x:Slot a) : Function.Injective (edgePage (b:=b) d g x) := by
  intro u v e
  have h:=congrArg (fun q:Page a r b=>turn x q.1) e
  change turn x (turn x (edgeWord d g u.1,u.2.1))=turn x (turn x (edgeWord d g v.1,v.2.1)) at h
  simp only [turn_turn] at h
  have h₁ : (g,u.1)=(g,v.1) := (Equiv.funSplitAt d (Fin r)).symm.injective (congrArg Prod.fst h)
  exact Prod.ext (congrArg Prod.snd h₁) (Prod.ext (congrArg Prod.snd h) (congrArg (fun q:Page a r b=>q.2.1) e))

theorem seeds_size (d:Fin a) : Fintype.card (Seeds d r b)=r^(a-1)*r^a*b := by
  have hh:Fintype.card {j:Fin a //j≠d}=a-1 := by
    simpa only [Fintype.card_fin,Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun j:Fin a=>j=d)
  simp only [Seeds,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,hh,Nat.mul_assoc]

theorem page_count : pages a r b=(r^a)^2*(4*b) := by
  simp [pages,Page,Cell,Word,Copies,pow_two,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem count_sum {X Y:Type} [Fintype X] [Fintype Y] (f:X↪Y) (q:Y→ℕ) (one:∀x,1≤q (f x)) :
    Fintype.card X≤∑y,q y := by
  classical
  calc
    Fintype.card X=∑_x:X,1 := by simp
    _≤∑x:X,q (f x) := sum_le_sum (fun x _=>one x)
    _=∑y∈univ.map f,q y := (sum_map _ _ _).symm
    _≤_ := sum_le_sum_of_subset (subset_univ _)

#print axioms edge_member
#print axioms edge_injective
#print axioms seeds_size
#print axioms page_count
#print axioms count_sum

end Paper7.SourceSeats
