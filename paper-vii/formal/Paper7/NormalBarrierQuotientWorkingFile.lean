import Paper7.NormalBarrierQuotientGaussianRun
import Paper7.NormalBarrierQuotientMatrixApply

/-! Short working files carry exactly the physical circuit header,
selected field element and computed Gaussian pivots. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Working
open QuadraticVerifier BinaryBasis RankReduction.Tape BinaryModulus BinaryModulus.Physical BinaryModulus.Physical.Voting SliceScore Gaussian
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def H (p : Case) := ChooseSlice.hdr p.ar
def B (p : Case) := mask (k_ p) p.b
def compact (p : Case) := Files.pair (H p) (B p)
def rows_ (p : Case) := PivotRows.listing (basis_ (fn_ p))
def file_ (p : Case) := Files.pair (compact p) (rows_ p)

theorem fields {α : Type} {s : α→Word} (p : α→Case) (input : Prints s (compact∘p)) :
    Prints s (H∘p) ∧ Prints s (B∘p) ∧ Prints s (fun x=>tally (p x).ar.p.w) ∧ Prints s (fun x=>tally (k_ (p x))) := by
  let c:=fun x=>ExplicitFile.word (p x).ar.p.C
  let w:=fun x=>tally (p x).ar.p.w
  let m:=fun x=>RawTape.bits (p x).ar.p.m
  have h:=input.then_ (fst_ (H∘p) (B∘p))
  have b:=input.then_ (snd_ (H∘p) (B∘p))
  have detail:=h.then_ (snd_ c (fun x=>Files.pair (w x) (m x)))
  exact ⟨h,b,detail.then_ (fst_ w m),b.length_.congr (fun x=>congrArg tally (NativeDfsLeaf.MaskFile.size ..))⟩

theorem request : Prints compact src_ := by
  obtain ⟨h,b,w,_⟩ := fields id (copy compact)
  let code_:=fun p : Case=>ExplicitFile.word p.ar.p.C
  let arity:=fun p : Case=>tally p.ar.p.w
  let m:=fun p : Case=>RawTape.bits p.ar.p.m
  let sub:=fun p=>Files.pair (arity p) (m p)
  have field:=(h.then_ (snd_ code_ sub)).then_ (snd_ arity m)
  have param : Prints compact (fun p=>RawTape.bits (ModulusScan.digits (k_ p) p.b)) :=
    b.congr (fun p=>(ModulusScan.Search.packed_bits ..).symm)
  exact (h.then_ (fst_ code_ sub)).both (w.both (field.both param))

theorem k_le (p : Case) : k_ p≤(compact p).length := by
  unfold compact;rw [NativeDfsLeaf.Product.pair_size,show (B p).length=k_ p from NativeDfsLeaf.MaskFile.size ..];omega
theorem w_le (p : Case) : p.ar.p.w≤(compact p).length := by
  change p.ar.p.w≤(Files.pair (Files.pair _ (Files.pair (tally p.ar.p.w) _)) _).length
  simp only [NativeDfsLeaf.Product.pair_size,tally,List.length_replicate];omega
theorem rows_short (p : Case) : (rows_ p).length≤10*((compact p).length+1)^2 := by
  have k:=k_le p
  have ranks:=(small (fn_ p) (q p)).trans k
  change (basis_ (fn_ p)).length≤(compact p).length at ranks
  change (PivotRows.listing (basis_ (fn_ p))).length≤_
  rw [PivotRows.list_size]
  have bound := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 6 k) 3) ranks
  change (6*k_ p+3)*(basis_ (fn_ p)).length≤_
  nlinarith

theorem prepared : ScaledRounds.Runs compact file_ (fun p=>q p*q p) q := by
  let out:=fun p=>PivotRows.listing (basis_ (fn_ p))
  let ctx:=fun p=>Files.pair (out p) (compact p)
  have post : Prints ctx file_ := (snd_ out compact).both (fst_ out compact)
  exact ScaledRounds.around (fun p=>Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (fun p=>Nat.two_pow_pos _)
    request Gaussian.work post 10 2 rows_short

theorem file_small (p : Case) : (file_ p).length≤14*((compact p).length+1)^2 := by
  have h:=rows_short p
  change (Files.pair (compact p) (rows_ p)).length≤_
  rw [NativeDfsLeaf.Product.pair_size];nlinarith

theorem rank_ : Computes file_ (fun p=>tally (basis_ (fn_ p)).length) := by
  have h:=fst_ compact rows_
  have rows:=snd_ compact rows_
  obtain ⟨_,_,_,k⟩ := fields id h
  have zero := (Slice.zeros k).congr (fun p=>by
    change mask (k_ p) 0=ShiftVector.bytes (0:X (k_ p))
    rw [←ShiftVector.digits];apply congrArg ShiftVector.bytes;funext i;simp [QuadraticVerifier.RankReduction.Physical.Walsh.character])
  let job := fun p : Case=>(⟨k_ p,basis_ (fn_ p),0⟩:MatrixApply.Task)
  have input : Prints file_ (MatrixApply.tag_∘job) := rows.both zero
  have bytes:=input.computes.then_ (MatrixApply.file.reindex job)
  exact (bytes.then_ (copy (MatrixApply.result_∘job)).length_.computes).congr (fun p=>congrArg tally (ShiftVector.size _))

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Working
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Working.prepared
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Working.rank_

