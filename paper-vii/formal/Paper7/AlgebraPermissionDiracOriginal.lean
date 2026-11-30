import Paper7.AlgebraPermissionDiracDegrees
import Paper7.AlgebraPermissionDiracExtension

/-! Dirac's original half-population minimum-degree condition, proved
through indexed path reversal and extension. -/
namespace Paper7.PermissionDirac
open Function Finset Equiv
open scoped Classical
variable {V : Type} [Fintype V] {R : V → V → Prop}

theorem indexed (large : 3≤Fintype.card V) (loop : Irreflexive R) (symmetric : Symmetric R)
    (degree : ∀ v, Fintype.card V ≤ 2*(neighbors (R:=R) v).card) :
    ∃ m : ℕ, ∃ positive : 0<m, ∃ f : Fin m ↪ V,
      (letI : NeZero m := ⟨by omega⟩; Cycle R f) ∧ Surjective f := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨m,positive,f,path,maximal⟩ := longest (R:=R)
  cases m with
  | zero => omega
  | succ m =>
    have first := first_inside positive symmetric f path maximal
    have last := last_inside positive symmetric f path maximal
    have budget : Fintype.card V ≤ (neighbors (R:=R) (f 0)).card +
        (neighbors (R:=R) (f (Fin.last m))).card := by
      have a := degree (f 0)
      have b := degree (f (Fin.last m))
      omega
    obtain ⟨k,hk,front,back⟩ := adjacent_position loop f first last budget
    let g := turned f k hk
    have closed : Cycle R g := close_path symmetric f path k hk front back
    refine ⟨m+1,positive,g,closed,?_⟩
    intro y
    by_contra! absent
    obtain ⟨i,z,out,edge⟩ := crossing positive loop symmetric degree g y absent
    obtain ⟨h,hh⟩ := cycle_extend positive symmetric g closed i z out edge
    have too := maximal (m+1+1) h hh
    omega

theorem permutation (large : 3≤Fintype.card V) (loop : Irreflexive R) (symmetric : Symmetric R)
    (degree : ∀ v, Fintype.card V ≤ 2*(neighbors (R:=R) v).card) :
    ∃ p : CycleCompletion.Spanning V, ∀ v, R v (p.val v) := by
  classical
  obtain ⟨m,positive,f,cycle,full⟩ := indexed large loop symmetric degree
  letI : NeZero m := ⟨by omega⟩
  let L := List.ofFn f
  have nd : L.Nodup := List.nodup_ofFn.mpr f.injective
  have mem (v : V) : v∈L := by
    obtain ⟨i,rfl⟩ := full v
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have all : {x | x∈L}=Set.univ := by ext x;simp [mem]
  refine ⟨⟨L.formPerm,all ▸ nd.isCycleOn_formPerm⟩,?_⟩
  intro v
  obtain ⟨i,rfl⟩ := full v
  have step := List.formPerm_apply_getElem L nd i.val (by simpa only [L,List.length_ofFn] using i.isLt)
  have next : (i+1).val=(i.val+1)%m := by
    change (i.val+1%m)%m=(i.val+1)%m
    exact Nat.add_mod_mod _ _ _
  have eq : L.formPerm (f i)=f (i+1) := by
    simpa only [L,List.length_ofFn,List.getElem_ofFn,←next] using step
  change R (f i) (L.formPerm (f i))
  rw [eq]
  exact cycle i

#print axioms indexed
#print axioms permutation
end Paper7.PermissionDirac
