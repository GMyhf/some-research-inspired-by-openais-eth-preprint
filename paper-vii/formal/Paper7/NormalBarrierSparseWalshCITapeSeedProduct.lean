import Paper7.NormalBarrierTracePhysicalCleanProduct
import Paper7.NormalBarrierTracePhysicalTrialFile
import Paper7.NormalBarrierQuotientFoldFiles

/-! Packed binary seed-field multiplication as a file operation.
The modulus and the two operands are all read from the same source;
the deterministic ordinary result can be passed to the next call. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.TapeSeed
open QuadraticVerifier RankReduction.Tape QuotientRecovery QuotientRecovery.BinaryBasis BinaryModulus BinaryModulus.Physical
open NativeDfsControl NativeDfsControl.Files NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def prodWidth:Term 1:=.var 0
def second_:Term 1:=prodWidth.plus prodWidth
def scratch_:Term 1:=second_.plus prodWidth
def code_:=clean prodWidth (.constant 0) prodWidth second_ scratch_
def output_:=resultAddress prodWidth scratch_

structure Product_ where
  d:ℕ
  g:Row (d+1)
  x:Row (d+1)
  y:Row (d+1)
def data_ (p:Product_) := RawTape.bits p.g++(RawTape.bits p.x++RawTape.bits p.y)
def src_ (p:Product_) := rawSource (by decide:1≤252) (fun _:Fin 1=>p.d+1) (data_ p)
def ans_ (p:Product_) := RawTape.bits (multiply p.g p.x p.y).1

theorem product_file : Prints src_ ans_ := by
  obtain ⟨D,o,f,A,e,exec,report⟩:=PermissionExposedSliceFile.ordinary code_ (by decide:1≤252) output_ prodWidth
  apply (copy src_).raw exec;intro p
  let k:=p.d+1
  let v:=fun _:Fin 1=>k
  let μ:=memory (data_ p)
  have fg:Encodes μ 0 p.g:=by
    intro i;change memory (RawTape.bits p.g++(RawTape.bits p.x++RawTape.bits p.y)) (0+i.val:ℕ)=_
    rw [Nat.zero_add,prefix_memory];exact Trial.bits_at _ i
    rw [RawTape.bits_length];exact i.isLt
  have fx:Encodes μ k p.x:=by
    intro i;have o_:=suffix_memory (RawTape.bits p.g) (RawTape.bits p.x++RawTape.bits p.y) i.val
    rw [RawTape.bits_length] at o_
    exact o_.trans ((prefix_memory _ _ _ (by rw [RawTape.bits_length];exact i.isLt)).trans (Trial.bits_at _ i))
  have fy:Encodes μ (k+k) p.y:=by
    intro i;have a:=suffix_memory (RawTape.bits p.g) (RawTape.bits p.x++RawTape.bits p.y) (k+i.val)
    have b:=suffix_memory (RawTape.bits p.x) (RawTape.bits p.y) i.val
    rw [RawTape.bits_length] at a b
    rw [Nat.add_assoc];exact a.trans (b.trans (Trial.bits_at _ i))
  have out:=clean_product prodWidth (.constant 0) prodWidth second_ scratch_ v μ p.g p.x p.y rfl
    (by change 0+k≤k+k+k ∧ k+k≤k+k+k ∧ k+k+k≤k+k+k;omega) fg fx fy
  apply (report v (data_ p)).trans
  change view _ _ k=RawTape.bits _
  rw [view_ofFn,RawTape.bits]
  exact congrArg List.ofFn (funext out.2)

theorem mult {α:Type} {s:α→Word} {d:α→ℕ} {g x y:(p:α)→Row (d p+1)}
    (gg:Prints s (fun p=>RawTape.bits (g p))) (xx:Prints s (fun p=>RawTape.bits (x p)))
    (yy:Prints s (fun p=>RawTape.bits (y p))) :
    Prints s (fun p=>RawTape.bits (multiply (g p) (x p) (y p)).1) := by
  let obj:=fun p:α=>(⟨d p,g p,x p,y p⟩:Product_)
  have width_:Prints s (fun p=>tally (d p+1)):=gg.length_.congr (fun p=>congrArg tally (RawTape.bits_length (g p)))
  have arg:Prints s (src_∘obj):=Files.frame s (by decide:1≤252) (fun p (_:Fin 1)=>d p+1) _ (fun _=>width_) (gg.append (xx.append yy))
  exact arg.then_ (product_file.reindex obj)

end Paper7.NormalBarrier.SparseWalshCI.TapeSeed
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeSeed.mult

