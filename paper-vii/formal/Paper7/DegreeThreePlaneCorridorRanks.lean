import Paper7.DegreeThreePlaneAddressInitial
import Mathlib.Data.Finset.Interval

/-! The vertical location of an installed wire is its rank among the
already inserted original destination addresses.  These finite counts
also identify the unique old wire in each physical swap column. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
open PlaneCross
open scoped Classical
variable {p:Address.Input}

def lower (p:Address.Input) (t:ℕ) (a:Address.A p):Finset (Address.A p):=
  Address.active p t (fun b=>b<a)
def below (p:Address.Input) (t:ℕ) (a:Address.A p):ℕ:=(lower p t a).card

@[simp] theorem mem_lower (t:ℕ) (a b:Address.A p):
    b∈lower p t a ↔ (Address.rank p b).val<t ∧ b<a:=Address.mem_active ..

theorem below_mono (t:ℕ) {a b:Address.A p} (le_:a≤b):below p t a≤below p t b:=by
  apply Finset.card_le_card
  intro j hj
  obtain ⟨old,lt⟩:=mem_lower .. |>.mp hj
  exact (mem_lower ..).mpr ⟨old,lt_of_lt_of_le lt le_⟩

theorem below_strict (t:ℕ) {a b:Address.A p} (old:(Address.rank p a).val<t) (lt:a<b):
    below p t a<below p t b:=by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro j hj
    obtain ⟨prior,small⟩:=mem_lower .. |>.mp hj
    exact (mem_lower ..).mpr ⟨prior,small.trans lt⟩
  · intro eq_
    have h:a∈lower p t b:=(mem_lower ..).mpr ⟨old,lt⟩
    rw [←eq_] at h
    exact lt_irrefl a ((mem_lower ..).mp h).2

theorem below_inj (t:ℕ) {a b:Address.A p} (ha:(Address.rank p a).val<t)
    (hb:(Address.rank p b).val<t) (eq_:below p t a=below p t b):a=b:=by
  rcases lt_trichotomy a b with lt|same|gt
  · exact False.elim (Nat.ne_of_lt (below_strict t ha lt) eq_)
  · exact same
  · exact False.elim (Nat.ne_of_lt (below_strict t hb gt) eq_.symm)

@[simp] theorem below_zero (a:Address.A p):below p 0 a=0:=by
  simp [below,lower,Address.active_zero]

theorem below_succ (t:Address.A p) (a:Address.A p):
    below p (t.val+1) a=below p t.val a+(if Address.order p t<a then 1 else 0):=by
  unfold below lower
  rw [Address.active_succ]
  have absent:Address.order p t∉Address.active p t.val (fun b=>b<a):=by simp
  split_ifs with lt
  · rw [Finset.card_insert_of_notMem absent]
  · omega

theorem below_final (a:Address.A p):below p (Compiler.count p) a=a.val:=by
  have same:lower p (Compiler.count p) a=Finset.Iio a:=by
    ext b;simp [mem_lower,(Address.rank p b).isLt]
  rw [below,same,Fin.card_Iio]

theorem crossing_lower (t:Address.A p):Address.cross p (Address.order p t)=lower p t.val (Address.order p t):=by
  ext b
  simp only [Address.cross,Finset.mem_filter,Finset.mem_univ,true_and,Address.cuts,mem_lower]
  have cmp:(Address.key p b<Address.key p (Address.order p t)) ↔ (Address.rank p b).val<t.val:=by
    simpa only [Address.rank_order] using (Address.rank_cmp p b (Address.order p t)).symm
  exact and_congr_left' cmp

theorem crossing_total (t:Address.A p):Address.C p (Address.order p t)=below p t.val (Address.order p t):=by
  unfold Address.C below;rw [crossing_lower]

theorem crossing_before (t:Address.A p) (a:Address.A p) (small:a<Address.order p t):
    Address.offset p (Address.order p t) a=below p t.val a:=by
  unfold Address.offset below
  rw [crossing_lower]
  apply congrArg Finset.card
  ext b
  simp only [Finset.mem_filter,mem_lower]
  constructor
  · rintro ⟨⟨old,_⟩,lt⟩;exact ⟨old,lt⟩
  · rintro ⟨old,lt⟩;exact ⟨⟨old,lt.trans small⟩,lt⟩

theorem crossing_rank (t:Address.A p) (z:Fin (Address.typedCrossings p t).length):
    let a:=Address.idAt p t.val (Address.typedCrossings p t)[z.val]
    (Address.rank p a).val<t.val ∧ a<Address.order p t ∧ below p t.val a=z.val:=by
  dsimp only
  let a:=Address.idAt p t.val (Address.typedCrossings p t)[z.val]
  have old:(Address.rank p a).val<t.val:=(Address.mem_old ..).mp (Address.id_mem ..)
  have cuts:Address.cuts p (Address.order p t) a:=(Address.coord_mem ..).mp (List.getElem_mem ..)
  refine ⟨old,cuts.2,?_⟩
  rw [←crossing_before t a cuts.2]
  exact Address.coord_index p t z

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths.below_final
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths.crossing_rank
