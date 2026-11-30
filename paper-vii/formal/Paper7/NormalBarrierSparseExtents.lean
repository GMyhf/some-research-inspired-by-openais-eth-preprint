import Paper7.NormalBarrierSparseFullRecovery
import Mathlib.Data.Nat.Choose.Bounds

/-! Explicit polynomial sizes for the actual candidate list, variable
jet, original source word and complete count/list output. -/
noncomputable section
namespace Paper7.NormalBarrier.Isolation.SparseExtents
open NativeDfsControl NativeDfsControl.Files OwnedLocals QuotientRecovery
attribute [local irreducible] BestRowFile.winning OwnedIsolation.rootVector ExtensionNetwork.Source.model

theorem prime_cap (w t : ℕ) : cap (w*t.choose 2+1)≤256*(w+t+1)^6 := by
  let n:=w+t+1
  have wp:w≤n:=by omega
  have tp:t≤n:=by omega
  have one:1≤n^3:=Nat.one_le_pow 3 n (by omega)
  have degree:w*t.choose 2≤n^3:=by
    calc
      w*t.choose 2≤w*t^2:=Nat.mul_le_mul_left _ (Nat.choose_le_pow t 2)
      _≤n*n^2:=Nat.mul_le_mul wp (Nat.pow_le_pow_left tp 2)
      _=n^3:=by ring
  have up:w*t.choose 2+1+2≤4*n^3:=by omega
  calc
    cap (w*t.choose 2+1)≤16*(4*n^3)^2:=Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left up 2)
    _=256*(w+t+1)^6:=by dsimp [n];ring

theorem whole_jet (w t p : ℕ) (hp:p∈2::candidates w t) :
    width w p≤257*(w+t+1)^7 := by
  let n:=w+t+1
  have prime:p≤256*n^6:=(BestRowFile.candidate_allowed w t hp).2.trans (prime_cap w t)
  have one:1≤n^7:=Nat.one_le_pow 7 n (by omega)
  have degree:w*(p-1)≤n*(256*n^6):=
    Nat.mul_le_mul (by omega) ((Nat.sub_le p 1).trans prime)
  have id_:n*(256*n^6)=256*n^7:=by ring
  rw [id_] at degree
  change 1+w*(p-1)≤257*n^7
  omega

theorem queries (a:SparseRecovery.Input C) :
    SparseRecovery.queryCount a≤259*(a.host.width+a.sparsity+1)^7 := by
  let n:=a.host.width+a.sparsity+1
  have one:1≤n^7:=Nat.one_le_pow 7 n (by omega)
  have six:n^6≤n^7:=Nat.pow_le_pow_right (by omega) (by omega)
  have linear:n≤n^7:=by simpa only [pow_one] using Nat.pow_le_pow_right (show 0<n by omega) (by decide : 1≤7)
  have cap_:cap (a.host.width*a.sparsity.choose 2+1)≤256*n^7:=
    (prime_cap a.host.width a.sparsity).trans (Nat.mul_le_mul_left _ six)
  have old:=SparseRecovery.queries a
  change SparseRecovery.queryCount a≤259*n^7
  have w:a.host.width≤n:=by omega
  omega

theorem source (a:SparseRecovery.Input C) :
    a.source.length=2*a.host.raw.length+a.sparsity+1 := by
  simp only [SparseFirstPass.Input.source,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]

theorem frames_size (xs:List α) (f:α→Word) (w:ℕ) (all:∀x∈xs,(f x).length=w) :
    (FoldFiles.frames (xs.map f)).length=xs.length*(2*w+1) := by
  induction xs with
  | nil=>simp [FoldFiles.frames]
  | cons x xs ih=>
      have len:=all x (List.mem_cons_self)
      have rest:=ih (fun y hy=>all y (List.mem_cons_of_mem x hy))
      change (pair (f x) (FoldFiles.frames (xs.map f))).length=(x::xs).length*(2*w+1)
      rw [NativeDfsLeaf.Product.pair_size,len,rest,List.length_cons]
      ring

theorem decoder_size (a:DecodeFile.Input) : a.answer.length=(2*a.w+3)*a.count+1 := by
  have words:(FoldFiles.frames a.answers).length=a.buckets.length*(2*a.w+1):=
    frames_size a.buckets a.word a.w (fun _ _=>by simp only [DecodeFile.Input.word,List.length_ofFn])
  have count_:a.buckets.length=a.count:=by
    simpa only [DecodeFile.Input.answers,List.length_map] using a.size
  change (pair (tally a.count) (FoldFiles.frames a.answers)).length=_
  rw [NativeDfsLeaf.Product.pair_size,words,count_]
  simp only [tally,List.length_replicate]
  ring

theorem complete_output (a:SparseRecovery.Input C) (W:Finset (Witness a.host.width))
    (size:W.card≤a.sparsity) (odd:∀A∈W,Odd (extensions a.host.model A).card)
    (no:∀A∉W,(extensions a.host.model A).card=0) :
    (SparseRecovery.answer a).length=(2*a.host.width+3)*W.card+1 := by
  have correct:=SparseRecovery.correct a W size odd no
  exact (decoder_size (SparseRecovery.decoder a)).trans
    (by rw [correct.1];rfl)

end Paper7.NormalBarrier.Isolation.SparseExtents
#print axioms Paper7.NormalBarrier.Isolation.SparseExtents.whole_jet
#print axioms Paper7.NormalBarrier.Isolation.SparseExtents.queries
#print axioms Paper7.NormalBarrier.Isolation.SparseExtents.complete_output
