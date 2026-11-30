import Paper7.AlgebraCommonSwitches
import Paper7.AlgebraSourceSeating

/-! Embedding all the chosen disjoint four-tuples in the very same
Hamiltonian rotation; translating the mixed counts to its literal live
arcs on the fixed three-occurrence ordinary CNF. -/

namespace Paper7.MixedDraw

open HCSwitch HCPermissions OrdinaryPermissions PermanentEncoding HamiltonianWitness Finset
open scoped Classical BigOperators

variable {V Q:Type} [Fintype V] [DecidableEq V] [Fintype Q] {N K:ℕ}

omit [Fintype V] in
theorem get_used (xs:List (Draw V)) (i:Fin xs.length) (v:Fin 4) :
    points (xs.get i) v∈used xs := by
  induction xs with
  | nil=>exact Fin.elim0 i
  | cons z xs ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · exact mem_union_left _ (mem_image.mpr ⟨v,mem_univ _,rfl⟩)
    · exact mem_union_right _ (ih j)

omit [Fintype V] in
theorem ports (xs:List (Draw V)) (ok:Legal xs) :
    Function.Injective (fun p:Fin xs.length×Fin 4=>points (xs.get p.1) p.2) := by
  induction xs with
  | nil=>intro p;exact Fin.elim0 p.1
  | cons z xs ih=>
    rintro ⟨i,s⟩ ⟨j,t⟩
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
    · intro e;exact Prod.ext rfl (ok.1.1 e)
    · intro e;change points z s=points (xs.get j) t at e;exact False.elim (ok.1.2 s (e.symm ▸ get_used xs j t))
    · intro e;change points (xs.get i) s=points z t at e;exact False.elim (ok.1.2 t (e ▸ get_used xs i s))
    · intro e
      have h:=ih ok.2 (a₁:=(i,s)) (a₂:=(j,t)) e
      exact congrArg (fun a:Fin xs.length×Fin 4=>(a.1.succ,a.2)) h

theorem fits (xs:List (Draw (Fin N))) (ok:Legal xs) : 4*xs.length≤N := by
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using
    (Fintype.card_le_of_injective _ (ports xs ok))

noncomputable def realization (xs:List (Draw (Fin N))) (ok:Legal xs) : Equiv.Perm (Fin N) :=
  SourceSeats.complete (Equiv.refl _) ⟨index (fits xs ok),index_injective _⟩ ⟨_,ports xs ok⟩

theorem realizes (xs:List (Draw (Fin N))) (ok:Legal xs) (i:Fin xs.length) (s:Fin 4) :
    HCSwitch.v (ring (fits xs ok) (realization xs ok)) i s=points (xs.get i) s :=
  SourceSeats.prescribed (Equiv.refl _) ⟨index (fits xs ok),index_injective _⟩ ⟨_,ports xs ok⟩ (i,s)

def picks (xs:List (Draw V)) (i:Fin xs.length) (v:Bool) : Fin 3 :=
  if v then 1 else if (xs.get i).2 then 2 else 0

theorem arc_first (xs:List (Draw (Fin N))) (ok:Legal xs) (i:Fin xs.length) :
    directed (ring (fits xs ok) (realization xs ok)) i (false,picks xs i false)=first (xs.get i) := by
  rw [directed,realizes,realizes]
  unfold picks first
  generalize xs.get i=y
  rcases y with ⟨⟨e,f⟩,b⟩;cases b <;> rfl

theorem arc_second (xs:List (Draw (Fin N))) (ok:Legal xs) (i:Fin xs.length) :
    directed (ring (fits xs ok) (realization xs ok)) i (true,picks xs i true)=second (xs.get i) := by
  rw [directed,realizes,realizes];rfl

theorem index_count {X:Type} (xs:List X) (f:X→Bool) :
    (∑i:Fin xs.length,(f (xs.get i)).toNat)=xs.countP f := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    change (∑i:Fin (xs.length+1),(f ((x::xs).get i)).toNat)=_
    rw [Fin.sum_univ_succ,List.countP_cons]
    change (f x).toNat+(∑i:Fin xs.length,(f (xs.get i)).toNat)=_
    rw [ih];cases f x <;> simp [Nat.add_comm]

theorem count_splits (C:Arc (Fin N)→Bool) (xs:List (Draw (Fin N))) (ok:Legal xs) :
    let arc:=directed (ring (fits xs ok) (realization xs ok))
    Fintype.card {i:Fin xs.length // C (arc i (false,picks xs i false))≠C (arc i (true,picks xs i true))}=count C xs := by
  simp only [arc_first,arc_second]
  classical
  rw [Fintype.card_subtype,count,←index_count]
  calc
    _=∑i:Fin xs.length,if C (first (xs.get i))≠C (second (xs.get i)) then (1:ℕ) else 0 := by rw [←Finset.sum_filter];simp
    _=_ := by
      apply sum_congr rfl;intro i _
      generalize xs.get i=z
      cases a:C (first z) <;> cases b:C (second z) <;> decide

/-- One actual fixed source restriction works for all colors. The
two path signs at each block are still fully independent inputs. -/
theorem common_source [Nonempty Q] [Nonempty (Fin N)] (root:Fin N) (hN:2≤N) (rep:Edge (loopless N)→Fin K)
    (C:Q→Arc (Fin N)→Bool) (k:ℕ) (balanced:∀q h,N*(N-1)≤20*(colors (C q) h).card)
    (room:1000*(4*k+2)≤N) :
    ∃(fit:4*k≤N) (σ:Equiv.Perm (Fin N)) (pick:Fin k→Bool→Fin 3),
      (∀s:Fin k→Bool→Bool,Fintype.card (model (immutable (loopless N) root (bits (fun _=>true)
        (fun e j=>if j=rep e then decide (enabled (ring fit σ) pick s e.val.1 e.val.2) else true))))=
          ∏i,((s i false).toNat+(s i true).toNat)) ∧
      ∀q,k/16384≤Fintype.card {i:Fin k // C q (directed (ring fit σ) i (false,pick i false))≠
          C q (directed (ring fit σ) i (true,pick i true))}+Nat.clog 2 (Fintype.card Q) := by
  obtain ⟨xs,len,ok,all⟩:=all_cuts C k balanced room
  subst k
  exact ⟨fits xs ok,realization xs ok,picks xs,
    fun s=>fixed_restriction rep root hN _ _ _ s,fun q=>(count_splits (C q) xs ok) ▸ all q⟩

#print axioms ports
#print axioms realizes
#print axioms count_splits
#print axioms common_source
end Paper7.MixedDraw
