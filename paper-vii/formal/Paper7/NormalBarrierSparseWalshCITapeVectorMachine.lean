import Paper7.NormalBarrierSparseWalshCITapeVectorBank
import Paper7.NormalBarrierSparseWalshCITapeParallelStage

/-! All coordinates of a measured or residual bank are gathered into
short vectors. The clock is linear in the large coordinate file. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.VectorRows
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation
open MainUniform MainUniform.Numbers TapeSeed MomentRows

set_option maxRecDepth 8000

def Bank.transactions {t:ℕ} (b:Bank t):=KeyedSums.entries (binCode b.p t) b.tr
def Bank.pending {t:ℕ} (b:Bank t):=SignedGroup.source (slots b.p t) (width b.p t) b.transactions
def Bank.bound {t:ℕ} (b:Bank t):=2*keyWidth b.p t+R b.p t+1
theorem bound_ (t:ℕ) (tp:0<t):N (@Bank.source t) Bank.bound := by
  let p:=@Bank.p t;let src:=@Bank.source t
  have self:Computes src (Origin.source∘p):=(copy src).computes
  obtain ⟨_,_,_,_,k⟩:=dims t tp self
  exact plus (plus (mul (const src 2) k) (R_ t self)) (const src 1)
theorem fit_ {t:ℕ} (b:Bank t) (x:Input t) (hx:x∈b.rows):((emit t).row x).length≤b.bound:=by
  obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx
  change (Files.pair (locKey a) (SignedGroup.word (R b.p t) (b.val a))).length≤_
  simp only [NativeDfsLeaf.Product.pair_size,locKey,addr,key_size,SignedGroup.word,encode_length,Bank.bound];exact le_rfl

theorem first (t:ℕ) (tp:0<t):LinearPipeline.Stage (@Bank.source t) Bank.file Bank.pending:=by
  obtain ⟨head_,emit_⟩:=short t tp
  have h:=LinearPipeline.mapStage (@Bank.source t) (emit t) (@Bank.rows t) (@Bank.bound t) head_ emit_ (bound_ t tp) (@fit_ t)
  have x:(fun b:Bank t=>MapRows.file (emit t) b.rows)=Bank.file:=funext input
  have y:(fun b:Bank t=>MapRows.result (emit t) b.rows)=Bank.pending:=funext sent
  rw [x,y] at h;exact h

theorem uniform {t:ℕ} (b:Bank t) (r:SignedGroup.Entry) (h:r∈b.transactions):r.1.length=width b.p t:=by
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp h;exact size q.1
theorem last (t:ℕ) (tp:0<t):LinearPipeline.Stage (@Bank.source t) Bank.pending Bank.output:=by
  let src:=@Bank.source t;let p:=@Bank.p t
  have self:Computes src (Origin.source∘p):=(copy src).computes
  obtain ⟨kw,w⟩:=widths t tp self
  have run:=LinearPipeline.signedStage src (fun b=>slots b.p t) (fun b=>width b.p t) (@Bank.transactions t) w kw (@uniform t)
  have y:(fun b:Bank t=>SignedGroup.result (slots b.p t) (width b.p t) b.transactions)=Bank.output:=funext out_
  rw [y] at run;exact run

theorem stage (t:ℕ) (tp:0<t):LinearPipeline.Stage (@Bank.source t) Bank.file Bank.output:=
  LinearPipeline.trans (first t tp) (last t tp)

theorem measured_stage (t:ℕ) (tp:0<t):LinearPipeline.Stage Origin.source (fun p=>MomentRows.bank p t) (fun p=>(observed p t).output) := by
  obtain ⟨D,o,A,e,run⟩:=stage t tp
  refine ⟨D,o,A,e,?_⟩;intro p
  obtain ⟨u,cu,stop⟩:=run (observed p t)
  rw [observed_file] at cu stop
  exact ⟨u,cu,stop⟩

theorem original_vectors (t:ℕ) (tp:0<t):LinearPipeline.Fast Origin.source (fun p=>(observed p t).output) (fun p=>2^(p.B t)) :=
  LinearPipeline.compose (src:=Origin.source) (x:=fun p=>MomentRows.bank p t) (y:=fun p=>(observed p t).output) (N:=fun p=>2^(p.B t)) (fun _=>Nat.two_pow_pos _) (physical_bank t tp) (measured_stage t tp)

end Paper7.NormalBarrier.SparseWalshCI.VectorRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.VectorRows.original_vectors

