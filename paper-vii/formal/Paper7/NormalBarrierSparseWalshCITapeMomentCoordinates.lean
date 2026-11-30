import Paper7.NormalBarrierSparseWalshCITapeMomentValues

/-! The unordered tape output has exactly one occurrence of every
actual measured coordinate. The coordinate witness only describes
the emitted bytes and is never supplied to the physical head. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.MomentRows
open NativeDfsControl.Files TapeSeed RawJobs

abbrev Loc (p:Origin) (t:ℕ):=Fin (seeds p t)×Fin (masks p)×Fin (2^(p.B t))
def locKey {p:Origin} {t:ℕ} (a:Loc p t):=addr p a.1 a.2.1 a.2.2
def locVal {p:Origin} {t:ℕ} (a:Loc p t):=measured p a.1 a.2.1 a.2.2
theorem loc_injective (p:Origin) (t:ℕ):Function.Injective (@locKey p t) := by
  rintro ⟨s,f,i⟩ ⟨j,g,b⟩ h;obtain ⟨rfl,rfl,rfl⟩:=(identify p s j f g i b).mp h;rfl

theorem address_range {t:ℕ} (p:Origin) (r:SignedGroup.Entry) (mem:r∈all_ p t):∃a:Loc p t,locKey a=r.1 := by
  obtain ⟨u,h,at_⟩:=List.mem_flatMap.mp mem
  rw [RawJobs.enumerated] at h
  obtain ⟨_,hs,h⟩:=List.mem_flatten.mp h;obtain ⟨s,rfl⟩:=List.mem_ofFn.mp hs
  obtain ⟨_,hf,h⟩:=List.mem_flatten.mp h;obtain ⟨f,rfl⟩:=List.mem_ofFn.mp hf
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
  rw [terms] at at_;split at at_
  · obtain ⟨g,rfl⟩:=List.mem_ofFn.mp at_;refine ⟨(s,g,i),?_⟩
    simp only [original,seed_item];rfl
  · rw [List.mem_singleton] at at_;subst r;refine ⟨(s,f,i),?_⟩
    simp only [flipped,seed_item,mask_item];rfl

def Row (p:Origin) (t:ℕ):={a:SignedGroup.Entry//a∈mergedRows p t}
theorem hasLoc {p:Origin} {t:ℕ} (r:Row p t):∃a:Loc p t,locKey a=r.val.1 := by
  have h:=((properties p t).2.1 r.val.1).mp (List.mem_map_of_mem r.property)
  obtain ⟨v,mem,same⟩:=List.mem_map.mp h
  obtain ⟨a,where_⟩:=address_range p v mem;exact ⟨a,where_.trans same⟩
def address {p:Origin} {t:ℕ} (r:Row p t):Loc p t:=Classical.choose (hasLoc r)
theorem address_key {p:Origin} {t:ℕ} (r:Row p t):locKey (address r)=r.val.1:=Classical.choose_spec (hasLoc r)
theorem address_onto (p:Origin) (t:ℕ) (a:Loc p t):∃r:Row p t,address r=a := by
  obtain ⟨r,mem,eq_,_⟩:=actual p a.1 a.2.1 a.2.2
  exact ⟨⟨r,mem⟩,loc_injective p t ((address_key ⟨r,mem⟩).trans eq_)⟩
theorem address_value {p:Origin} {t:ℕ} (r:Row p t):
    r.val.2/(2:ℤ)^(p.B t+1)=locVal (address r) := by
  obtain ⟨uniq,_,total⟩:=properties p t
  have eq_:=member_mass _ uniq _ r.property
  rw [←address_key r,total] at eq_
  change SignedGroup.mass (addr p (address r).1 (address r).2.1 (address r).2.2) (all_ p t)=_ at eq_
  rw [total_mass] at eq_;rw [←eq_];exact divide ..

def order (p:Origin) (t:ℕ):List (Loc p t):=(mergedRows p t).attach.map (@address p t)
theorem full (p:Origin) (t:ℕ) (a:Loc p t):a∈order p t := by
  obtain ⟨i,hi⟩:=address_onto p t a
  exact List.mem_map.mpr ⟨i,List.mem_attach _ i,hi⟩
theorem keys (p:Origin) (t:ℕ):(order p t).map locKey=(mergedRows p t).map Prod.fst := by
  simp only [order,List.map_map]
  trans ((mergedRows p t).attach.map Subtype.val).map Prod.fst
  · rw [List.map_map];apply List.map_congr_left;intro x _;exact address_key x
  · rw [List.map_map];exact List.attach_map_val
theorem distinct (p:Origin) (t:ℕ):(order p t).Nodup := by
  have uniq:((order p t).map locKey).Nodup:=by rw [keys];exact (properties p t).1
  exact uniq.of_map _

end Paper7.NormalBarrier.SparseWalshCI.MomentRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.MomentRows.address_value
#print axioms Paper7.NormalBarrier.SparseWalshCI.MomentRows.distinct

