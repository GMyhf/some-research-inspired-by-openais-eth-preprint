import Paper7.NormalBarrierSparseWalshCITapeMomentTerms
import Paper7.NormalBarrierSparseWalshCITapeRawOrder
import Paper7.NormalBarrierSparseWalshCITapeSignedExact

/-! The finite fields actually carried in the sorting keys uniquely
identify the requested seed, mask and transformed bin. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.MomentRows
open NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers TapeSeed RawJobs

def addr {t:ℕ} (p:Origin) (s:Fin (seeds p t)) (f:Fin (masks p)) (i:Fin (2^(p.B t))) :=
  key p t s.val f.val i.val

theorem cell_injective (w:ℕ) (i j:Fin w) (h:cell w i.val=cell w j.val):i=j := by
  have norm (a:Fin w):((cell w a.val).flatMap keep).length=a.val := by
    rw [cell,Nat.min_eq_left a.isLt.le,List.flatMap_append,zeros,List.append_nil]
    change ((List.replicate a.val true).flatMap keep).length=_
    rw [ones];exact List.length_replicate
  exact Fin.ext ((norm i).symm.trans ((congrArg (fun b=>(b.flatMap keep).length) h).trans (norm j)))

theorem identify {t:ℕ} (p:Origin) (s j:Fin (seeds p t)) (f h:Fin (masks p))
    (i b:Fin (2^(p.B t))):addr p s f i=addr p j h b↔s=j ∧ f=h ∧ i=b := by
  constructor
  · intro eq_
    have a:=PermissionBridgeOrdinary.pair_injective (PermissionBridgeOrdinary.pair_injective eq_).2
    have c:=PermissionBridgeOrdinary.pair_injective a.2
    have wide (i:Fin (2^(p.B t))):i.val<2^(p.B t+1):=i.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have ie:=MeasurementVector.bitword_injective (w:=p.B t+1) ⟨i.val,wide i⟩ ⟨b.val,wide b⟩ (by
      simpa only [SignedGroup.word,Int.cast_natCast] using c.2)
    exact ⟨cell_injective _ _ _ a.1,cell_injective _ _ _ c.1,Fin.ext (congrArg (@Fin.val (2^(p.B t+1))) ie)⟩
  · rintro ⟨rfl,rfl,rfl⟩;rfl

theorem seed_item {t:ℕ} (p:Origin) (j:Fin (seeds p t)) (f:Fin (masks p)) (i:Fin (2^(p.B t))):
    seed (item p j f i)=j.val := by
  change ((j.val*masks p+f.val)/masks p)%seeds p t=_
  rw [Nat.mul_comm j.val,Nat.mul_add_div (show 0<masks p from Nat.succ_pos p.v),Nat.div_eq_of_lt f.isLt,Nat.add_zero,Nat.mod_eq_of_lt j.isLt]
theorem mask_item {t:ℕ} (p:Origin) (j:Fin (seeds p t)) (f:Fin (masks p)) (i:Fin (2^(p.B t))):
    mask (item p j f i)=f.val := by
  change (j.val*masks p+f.val)%masks p=_
  rw [Nat.mul_add_mod',Nat.mod_eq_of_lt f.isLt]
theorem base_item {t:ℕ} (p:Origin) (j:Fin (seeds p t)) (f:Fin (masks p)) (i:Fin (2^(p.B t))):
    base (item p j f i)=(2:ℤ)^p.v*RawJobs.raw p j f i := by rw [base,RawJobs.true_value];rfl

theorem item_mem {t:ℕ} (p:Origin) (j:Fin (seeds p t)) (f:Fin (masks p)) (i:Fin (2^(p.B t))):
    item p j f i∈jobs p t := by
  rw [RawJobs.enumerated]
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_flatten.mpr
    ⟨_,List.mem_ofFn.mpr ⟨f,rfl⟩,List.mem_ofFn.mpr ⟨i,rfl⟩⟩⟩

def clear (p:Origin):Fin (masks p):=⟨0,Nat.succ_pos _⟩
theorem exists_key {t:ℕ} (p:Origin) (s:Fin (seeds p t)) (f:Fin (masks p)) (i:Fin (2^(p.B t))):
    addr p s f i∈(all_ p t).map Prod.fst := by
  let r:=item p s (clear p) i
  apply List.mem_map.mpr
  refine ⟨original r f.val,List.mem_flatMap.mpr ⟨r,item_mem ..,?_⟩,?_⟩
  · have same:mask r=0:=mask_item .. 
    rw [terms,if_pos same];exact List.mem_ofFn.mpr ⟨f,rfl⟩
  · change key p t (seed r) f.val i.val=_
    rw [show seed r=s.val from seed_item ..];rfl

end Paper7.NormalBarrier.SparseWalshCI.MomentRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.MomentRows.identify
#print axioms Paper7.NormalBarrier.SparseWalshCI.MomentRows.exists_key

