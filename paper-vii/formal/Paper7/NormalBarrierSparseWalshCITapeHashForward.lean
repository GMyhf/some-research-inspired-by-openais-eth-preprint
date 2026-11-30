import Paper7.NormalBarrierSparseWalshCITapeHashGrid
import Paper7.NormalBarrierSparseWalshCITapeMomentNormalize

/-! Real forward hashing of an intermediate frequency. The output
uses the same binary bin labels as the physically normalized bank. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.HashGrid
open QuadraticVerifier QuotientRecovery BinaryModulus TraceSlices Condenser TapeSeed WalshTape
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers

abbrev Query (t:ℕ):=Σs:Seed t,X s.1.v
def file {t:ℕ} (x:Query t):=Files.pair (seedCtx x.1) (ShiftVector.bytes x.2)
def h {t:ℕ} (x:Query t):=maps (x.1.1.lib t) x.1.2 x.2
def bin {t:ℕ} (x:Query t):Fin (2^(x.1.1.B t)):=(numbered _).symm (h x)

theorem forward (t:ℕ) (tp:0<t):Computes (@file t) (fun x=>ShiftVector.bytes (h x)) := by
  let s:=@file t;let p:=fun x:Query t=>x.1.1
  have all_:Computes s s:=(copy s).computes
  have origin:Computes s (Origin.source∘p):=all_.first.first
  have m:=all_.first.then_ ((grid t tp).reindex Sigma.fst)
  have b:=origin.then_ ((B_ t tp).reindex p)
  have v:=origin.then_ (padded_.reindex p)
  let ctx:=fun x:Query t=>Files.pair (tally ((p x).B t)) (Files.pair (tally (p x).v)
    (Files.pair (ShiftVector.bytes x.2) (TapeAffine.grid (mat x.1))))
  have prep:Computes s ctx:=b.both (v.both (all_.second.both m))
  have d:=copy ctx
  let job:=fun x:Query t=>(⟨(p x).B t,(p x).v,x.2,mat x.1,0⟩:TapeAffine.Job)
  have zeros:Prints ctx (fun x=>ShiftVector.bytes (0:X ((p x).B t))):=(Physical.Slice.zeros d.first).congr (by
    intro x;rw [←ShiftVector.digits];apply congrArg ShiftVector.bytes;funext i;simp [RankReduction.Physical.Walsh.character])
  have arg:Prints ctx (TapeAffine.source_∘job):=Files.frame ctx (by decide:2≤252) (fun x=>TapeAffine.dims ((p x).B t) (p x).v) _
    (by intro j;fin_cases j;exact d.first;exact d.second.first) (d.second.second.first.append (d.second.second.second.append zeros))
  apply (prep.then_ (arg.then_ (TapeAffine.printed.reindex job)).computes).congr
  intro x;exact congrArg ShiftVector.bytes (apply_ x.1 x.2)

theorem ordinal {α:Type} {src:α→Word} {B:α→ℕ} {v:(x:α)→X (B x)} (value:Computes src (fun x=>ShiftVector.bytes (v x))):
    Words.Out src (fun x=>B x+1) (fun x=>(((numbered (B x)).symm (v x)).val:ℤ)) := by
  let chart:=fun x=>((numbered (B x)).symm (v x))
  let in_:=fun x=>ShiftVector.bytes (v x)
  have reverse_:Prints in_ (fun x=>ShiftVector.bytes (WalshTape.Coordinates.reverse_ _ (v x))):=WordRows.reverse_vector (copy in_)
  apply ((value.then_ reverse_.computes).append (constant src [false]).computes).congr
  intro x;let i:=chart x
  have at_:v x=WalshTape.Coordinates.big (B x) i.val:=
    ((numbered (B x)).apply_symm_apply (v x)).symm.trans (Recovered.numbered_big _ i)
  have rev:WalshTape.Coordinates.reverse_ _ (v x)=RankReduction.Physical.Walsh.character (B x) i.val:=by
    conv_lhs=>rw [at_]
    funext j;change RankReduction.Physical.Walsh.character _ _ j.rev.rev=_;rw [Fin.rev_rev]
  change ShiftVector.bytes (WalshTape.Coordinates.reverse_ _ (v x))++[false]=encode _ ((i.val:ℤ):FinitePrecision.Word (B x+1))
  rw [rev,ShiftVector.digits,Int.cast_natCast,encode_cast,NativeBinaryGeometrySplit.low_split,Nat.div_eq_of_lt i.isLt];rfl

theorem binary (t:ℕ) (tp:0<t):Words.Out (@file t) (fun x=>x.1.1.B t+1) (fun x=>((bin x).val:ℤ)):=
  ordinal (forward t tp)

end Paper7.NormalBarrier.SparseWalshCI.HashGrid
#print axioms Paper7.NormalBarrier.SparseWalshCI.HashGrid.binary

