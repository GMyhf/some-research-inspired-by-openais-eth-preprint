import Paper7.NormalBarrierSparseWalshCITapeMomentMass
import Paper7.NormalBarrierSparseWalshCITapeMomentMachine

/-! Normalizing the actual signed sum at an output key gives the exact
bit-selected bucket of the original padded Walsh spectrum. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.MomentRows
open NativeDfsControl.Files NativeBinary QuadraticVerifier QuotientRecovery TraceSlices FastWalsh WalshTape Storage Condenser TapeSeed RawJobs

def measured {t:ℕ} (p:Origin) (s:Fin (seeds p t)) (f:Fin (masks p)) (i:Fin (2^(p.B t))):ℤ:=
  Decoding.observed (fun j x=>maps (p.lib t) j x) (target p.c) s (flagAt f) (Coordinates.big (p.B t) i.val)
theorem divide {t:ℕ} (p:Origin) (s:Fin (seeds p t)) (f:Fin (masks p)) (i:Fin (2^(p.B t))):
    numerator p s f i/(2:ℤ)^(p.B t+1)=measured p s f i := by
  let c:=extended (predicate p.c);let m:=(p.lib t)[s.val]
  have obs:TapeRead.observation c m (flagAt f) i.val=measured p s f i:=TapeRead.observation_exact c m (flagAt f) i.val i.isLt
  have read_ (a:Fin (masks p)):TapeRead.read_ (p.B t+1) (TapeRead.sample c m (flagAt a)) i.val=RawJobs.raw p s a i:=
    TapeRead.frequency (signal p s a) i.val i.isLt
  have root:TapeRead.read_ (p.B t+1) (TapeRead.sample c m none) i.val=RawJobs.raw p s (clear p) i:=read_ (clear p)
  apply Eq.trans _ obs
  cases f using Fin.cases with
  | zero=>
    have r:(0:Fin (p.v+1))=clear p:=rfl
    simp only [numerator,r,if_true,weight]
    change (_+_)/(2:ℤ)^(p.B t+1)=(2:ℤ)^p.v*TapeRead.read_ (p.B t+1) (TapeRead.sample c m none) i.val/(2:ℤ)^(p.B t)
    rw [root,←two_mul,pow_succ',Int.mul_ediv_mul_of_pos _ _ (by decide : (0:ℤ)<2)]
  | succ f=>
    have ne:f.succ≠clear p:=by intro h;have eq_:=congrArg Fin.val h;change f.val+1=0 at eq_;omega
    have mask_:TapeRead.read_ (p.B t+1) (TapeRead.sample c m (some f)) i.val=RawJobs.raw p s f.succ i:=read_ f.succ
    simp only [numerator,if_neg ne,weight]
    change (_-_)/(2:ℤ)^(p.B t+1)=(2:ℤ)^p.v*(TapeRead.read_ (p.B t+1) (TapeRead.sample c m none) i.val-
      TapeRead.read_ (p.B t+1) (TapeRead.sample c m (some f)) i.val)/(2*(2:ℤ)^(p.B t))
    rw [root,mask_,pow_succ',mul_sub]

def mergedRows (p:Origin) (t:ℕ):=SignedGroup.sums none (SignedGroup.arranged (all_ p t) (keyWidth p t))

theorem properties (p:Origin) (t:ℕ):
    let ys:=mergedRows p t
    (ys.map Prod.fst).Nodup ∧ (∀k,k∈ys.map Prod.fst↔k∈(all_ p t).map Prod.fst) ∧
      ∀k,SignedGroup.mass k ys=SignedGroup.mass k (all_ p t) := by
  apply SignedGroup.exact_buckets
  intro a h;obtain ⟨r,mem,where_⟩:=List.mem_flatMap.mp h;rw [←(members p t r mem).1];exact term_width r a where_

theorem no_other (k:Word) (xs:List SignedGroup.Entry) (absent:k∉xs.map Prod.fst):SignedGroup.mass k xs=0 := by
  induction xs with
  | nil=>rfl
  | cons a rs ih=>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    simp [SignedGroup.mass_cons,SignedGroup.value,Ne.symm absent.1,ih absent.2]
theorem member_mass (xs:List SignedGroup.Entry) (unique:(xs.map Prod.fst).Nodup) (a:SignedGroup.Entry)
    (h:a∈xs):SignedGroup.mass a.1 xs=a.2 := by
  induction xs with
  | nil=>simp at h
  | cons b rs ih=>
    have u:=List.nodup_cons.mp unique
    rcases List.mem_cons.mp h with rfl|later
    · simp [SignedGroup.mass_cons,SignedGroup.value,no_other _ _ u.1]
    · have ne:b.1≠a.1:=by intro same;exact u.1 (same ▸ List.mem_map_of_mem later)
      simp [SignedGroup.mass_cons,SignedGroup.value,ne,ih u.2 later]

theorem actual {t:ℕ} (p:Origin) (s:Fin (seeds p t)) (f:Fin (masks p)) (i:Fin (2^(p.B t))):
    ∃r∈mergedRows p t,r.1=addr p s f i ∧ r.2=numerator p s f i := by
  obtain ⟨unique,keys,total⟩:=properties p t
  obtain ⟨r,mem,at_⟩:=List.mem_map.mp ((keys _).mpr (exists_key p s f i))
  have eq_:=member_mass _ unique r mem
  rw [at_,total,total_mass] at eq_
  exact ⟨r,mem,at_,eq_.symm⟩

end Paper7.NormalBarrier.SparseWalshCI.MomentRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.MomentRows.divide
#print axioms Paper7.NormalBarrier.SparseWalshCI.MomentRows.actual

