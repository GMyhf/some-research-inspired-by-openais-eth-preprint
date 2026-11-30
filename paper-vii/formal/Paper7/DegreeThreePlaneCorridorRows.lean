import Paper7.DegreeThreePlaneCorridorRanks

/-! Integer row coordinates throughout a complete insertion phase.  The
state is computed from original destination addresses, so it includes
future wires and phases with no crossings. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
open PlaneCross
open scoped Classical
variable {p:Address.Input}

theorem active_card (t:Address.A p):
    (Address.active p t.val (fun _=>True)).card=t.val:=by
  let S:=Address.active p t.val (fun _=>True)
  have eq_:(S.image (Address.rank p))=Finset.Iio t:=by
    ext a
    simp only [Finset.mem_image,Finset.mem_Iio]
    constructor
    · rintro ⟨b,hb,rfl⟩;exact (Address.mem_active ..).mp hb |>.1
    · intro lt
      exact ⟨Address.order p a,(Address.mem_active ..).mpr ⟨by simpa using lt,True.intro⟩,Address.rank_order ..⟩
  have h:=congrArg Finset.card eq_
  rw [Finset.card_image_of_injective S (Address.rank_inj p),Fin.card_Iio] at h
  exact h

theorem below_le (t:Address.A p) (a:Address.A p):below p t.val a≤t.val:=by
  calc below p t.val a≤(Address.active p t.val (fun _=>True)).card:=?_ 
       _=t.val:=active_card t
  apply Finset.card_le_card
  intro b hb
  exact (Address.mem_active ..).mpr ⟨((mem_lower ..).mp hb).1,True.intro⟩

theorem below_lt (t:Address.A p) (a:Address.A p) (old:(Address.rank p a).val<t.val):
    below p t.val a<t.val:=by
  calc below p t.val a<(Address.active p t.val (fun _=>True)).card:=?_
       _=t.val:=active_card t
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro b hb
    exact (Address.mem_active ..).mpr ⟨((mem_lower ..).mp hb).1,True.intro⟩
  · intro eq_
    have h:a∈Address.active p t.val (fun _=>True):=(Address.mem_active ..).mpr ⟨old,True.intro⟩
    rw [←eq_] at h
    exact lt_irrefl a ((mem_lower ..).mp h).2

def startRow (p:Address.Input) (t:ℕ) (a:Address.A p):ℤ:=
  if (Address.rank p a).val<t then (Compiler.count p:ℤ)-t+below p t a
  else (Compiler.count p:ℤ)-1-(Address.rank p a).val

def phaseRow (p:Address.Input) (t:Address.A p) (z:ℕ) (a:Address.A p):ℤ:=
  if (Address.rank p a).val<t.val then
    (Compiler.count p:ℤ)-t.val+below p t.val a-(if below p t.val a<z then 1 else 0)
  else if (Address.rank p a).val=t.val then (Compiler.count p:ℤ)-1-t.val+z
  else (Compiler.count p:ℤ)-1-(Address.rank p a).val

theorem row_zero (t:Address.A p) (a:Address.A p):phaseRow p t 0 a=startRow p t.val a:=by
  unfold phaseRow startRow
  split_ifs with old equal <;>simp_all

theorem start_zero (a:Address.A p):startRow p 0 a=(Compiler.count p:ℤ)-1-(Address.rank p a).val:=by
  simp [startRow]

theorem start_final (a:Address.A p):startRow p (Compiler.count p) a=a.val:=by
  simp [startRow,(Address.rank p a).isLt,below_final]

theorem phase_end (t:Address.A p) (a:Address.A p):
    phaseRow p t (Address.C p (Address.order p t)) a=startRow p (t.val+1) a:=by
  rw [crossing_total]
  unfold phaseRow startRow
  rw [below_succ]
  by_cases old:(Address.rank p a).val<t.val
  · have old':(Address.rank p a).val<t.val+1:=by omega
    simp only [old,old',if_true,Nat.cast_add,Nat.cast_one]
    by_cases small:a<Address.order p t
    · have less:=below_strict t.val old small
      have no:¬Address.order p t<a:=not_lt_of_gt small
      simp only [less,no,if_true,if_false,Nat.cast_zero]
      omega
    · have neq:a≠Address.order p t:=by
        intro eq_;rw [eq_,Address.rank_order] at old;omega
      have greater:Address.order p t<a:=lt_of_le_of_ne (le_of_not_gt small) (Ne.symm neq)
      have more:=below_mono t.val greater.le
      simp only [not_lt_of_ge more,greater,if_false,if_true,Nat.cast_one]
      omega
  · by_cases equal:(Address.rank p a).val=t.val
    · have eq_:a=Address.order p t:=by
        apply (Address.rank_inj p)
        rw [Address.rank_order];exact Fin.ext equal
      have old':(Address.rank p a).val<t.val+1:=by omega
      rw [if_neg old,if_pos equal,if_pos old']
      simp only [Nat.cast_add,Nat.cast_one]
      rw [eq_]
      simp only [lt_self_iff_false,if_false,Nat.cast_zero]
      omega
    · have later:¬(Address.rank p a).val<t.val+1:=by omega
      simp only [old,equal,later,if_false]

theorem phase_bounds (t:Address.A p) (z:ℕ) (bound:z≤Address.C p (Address.order p t)) (a:Address.A p):
    0≤phaseRow p t z a ∧ phaseRow p t z a<(Compiler.count p:ℤ):=by
  have tb:=t.isLt
  have ab:=(Address.rank p a).isLt
  have zb:z≤t.val:=bound.trans ((crossing_total t) ▸ below_le t (Address.order p t))
  unfold phaseRow
  split_ifs with old crossed equal
  · have h:=below_lt t a old;omega
  · have h:=below_lt t a old;omega
  · omega
  · omega

def swapRow (lo x:ℤ):ℤ:=if x=lo then lo+1 else if x=lo+1 then lo else x

theorem phase_step (t:Address.A p) (z:ℕ) (a:Address.A p):
    phaseRow p t (z+1) a=swapRow ((Compiler.count p:ℤ)-1-t.val+z) (phaseRow p t z a):=by
  unfold phaseRow swapRow
  by_cases old:(Address.rank p a).val<t.val
  · simp only [old,if_true,Nat.cast_add,Nat.cast_one]
    by_cases less:below p t.val a<z
    · have less':below p t.val a<z+1:=by omega
      simp only [less,less',if_true]
      split_ifs <;>omega
    · by_cases equal:below p t.val a=z
      · have less':below p t.val a<z+1:=by omega
        rw [if_neg less,if_pos less']
        rw [equal]
        split_ifs <;>omega
      · have later:¬below p t.val a<z+1:=by omega
        simp only [less,later,if_false]
        split_ifs <;>omega
  · by_cases equal:(Address.rank p a).val=t.val
    · rw [if_neg old,if_neg old,if_pos equal,if_pos equal]
      simp only [ite_true,eq_self,Nat.cast_add,Nat.cast_one]
      omega
    · simp only [old,equal,if_false]
      split_ifs <;>omega

end Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths.phase_end
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.OuterSkeleton.Paths.phase_step
