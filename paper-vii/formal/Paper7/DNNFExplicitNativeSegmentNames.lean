import Paper7.DNNFExplicitNativeRecoveredSlots
import Paper7.PermissionBareOccupied

/-! A segment is printed by its two full base-64 word numbers and by
its copy/slot rank. Reserved labels have exactly two low zero digits;
on those fibers a single last-timestep load bit decides vacancy. -/
namespace Paper7.DNNF.Explicit.NativeLayout
open PermissionExposedFirstFit SourceSeats ExposureSeats
open scoped BigOperators

def allSegments (k b:ℕ):Segment k 64 b≃
    (Fin (64^(k+2))×Fin (64^(k+2)))×Fin (reserveCount k b):=
  (segmentChart k 64 b).trans ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).prodCongr (within k b).symm)

theorem cons_number {k:ℕ} (w:Fin k→Fin 64) (d:Fin 64):
    (finFunctionFinEquiv (Fin.cases d w)).val=d.val+64*(finFunctionFinEquiv w).val:=by
  rw [finFunctionFinEquiv_apply,Fin.sum_univ_succ,finFunctionFinEquiv_apply,Finset.mul_sum]
  simp only [Fin.cases_zero,Fin.cases_succ,Fin.val_zero,pow_zero,Nat.mul_one,Fin.val_succ,pow_succ]
  congr 1;apply Finset.sum_congr rfl;intro j _;ring

theorem padded_label (k:ℕ) (u:Fin (labels k)):
    (finFunctionFinEquiv (label k u)).val=4096*u.val:=by
  change (finFunctionFinEquiv (Fin.cases (0:Fin 64) (Fin.cases (0:Fin 64) (finFunctionFinEquiv.symm u)))).val=_
  rw [cons_number,cons_number,Equiv.apply_symm_apply]
  change 0+64*(0+64*u.val)=4096*u.val;ring

theorem seat_name (k b:ℕ) (r c:Fin (labels k)) (z:Fin (reserveCount k b)):
    let key:=allSegments k b (seatOf k b r c z)
    key.1.1.val=4096*r.val ∧ key.1.2.val=4096*c.val ∧ key.2=z:=by
  simp only [allSegments,seatOf,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.prodCongr_apply]
  exact ⟨padded_label ..,padded_label ..,(within k b).symm_apply_apply z⟩

variable (N:ℕ) [NeZero N]
def Reserved (u:Segment (short N) 64 (pages N)):=u∈Set.range (place N)

theorem is_reserved (u:Segment (short N) 64 (pages N)):
    let key:=allSegments (short N) (pages N) u
    Reserved N u ↔ ∃r c:Fin (buckets N),key.1.1.val=4096*r.val ∧ key.1.2.val=4096*c.val ∧
      key.2.val<state (capacity N) (endpointPair N) (wires N) r c:=by
  let key:=allSegments (short N) (pages N) u
  let es:=endpointPair N;let R:=capacity N
  dsimp only;change _ ↔ ∃r c:Fin (buckets N),key.1.1.val=_ ∧ key.1.2.val=_ ∧ key.2.val<_
  constructor
  · rintro ⟨⟨w,b⟩,eq⟩
    let i:=wireId N w
    let r:=PermissionExposedFirstFit.owner (es i.val) b;let c:=color R es i.val
    have bound:=ordinal_lt R _ _ es b (slack N) (fun r=>((monotone_mass _ r) i.isLt).trans (sparse (indexed N) 9 (degree N) r))
    let z:Fin R:=⟨ordinal R es i.val b,bound⟩
    change seatOf (short N) (pages N) r c z=u at eq
    have named:=seat_name (short N) (pages N) r c z;rw [eq] at named
    exact ⟨r,c,named.1,named.2.1,(congrArg Fin.val named.2.2).trans_lt
      ((PermissionBareOccupied.interval R es (wires N) r c z.val).mp ⟨i,b,rfl,rfl,rfl⟩)⟩
  · rintro ⟨r,c,hr,hc,hz⟩
    obtain ⟨i,b,row,col,rank_⟩:=(PermissionBareOccupied.interval R es (wires N) r c key.2.val).mpr hz
    refine ⟨((wireId N).symm i,b),?_⟩
    change seatOf (short N) (pages N) _ _ _=u
    apply (allSegments (short N) (pages N)).injective
    let j:=wireId N ((wireId N).symm i)
    have same:j=i:=Equiv.apply_symm_apply ..
    have bound:=ordinal_lt R _ _ es b (slack N) (fun r=>((monotone_mass _ r) j.isLt).trans (sparse (indexed N) 9 (degree N) r))
    let z:Fin R:=⟨ordinal R es j.val b,bound⟩
    have named:=seat_name (short N) (pages N) (PermissionExposedFirstFit.owner (es j.val) b) (color R es j.val) z
    apply Prod.ext
    · apply Prod.ext <;> apply Fin.ext
      · exact named.1.trans ((congrArg (fun c:Fin (buckets N)=>4096*c.val) (same ▸ row)).trans hr.symm)
      · exact named.2.1.trans ((congrArg (fun c:Fin (buckets N)=>4096*c.val) (same ▸ col)).trans hc.symm)
    · apply Fin.ext
      exact (congrArg Fin.val named.2.2).trans (show ordinal R es j.val b=key.2.val by rw [same];exact rank_)

end Paper7.DNNF.Explicit.NativeLayout
#print axioms Paper7.DNNF.Explicit.NativeLayout.is_reserved
