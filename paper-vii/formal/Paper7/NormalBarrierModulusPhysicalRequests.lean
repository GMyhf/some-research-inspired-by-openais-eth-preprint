import Paper7.NormalBarrierModulusPhysicalSelection
import Paper7.NativePublicNumberFiles
import Paper7.NativeDfsLeafProductLoop
import Paper7.NativeDfsPolynomialFiles

/-! The candidate file supplies its own degree. The outer worker computes
the half degree, prepares a real division-search request, and stores the
first accepted candidate while advancing its physical fixed-width word. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
structure Job where
  k:ℕ
  j:ℕ
  positive:0<k
  live:j<2^k
def state (k j:ℕ):Word:=pair (mask k j) (best k j)
def src (a:Job):Word:=false::state a.k a.j
def ask (a:Job):Input:=Counter.input (digits a.k a.j) (a.k/2)
def answer (a:Job):Word:=[bad a.k a.j]
def result (a:Job):Word:=decide (a.j+1=2^a.k)::state a.k (a.j+1)
def saved (a:Job):Word:=pair (answer a) (src a)
def current (a:Job):Word:=mask a.k a.j
def prior (a:Job):Word:=best a.k a.j

theorem state_size (k j:ℕ):(state k j).length≤3*k+1:=by
  rw [state,NativeDfsLeaf.Product.pair_size,size];have:=best_size k j;omega
theorem cursor:Prints src current:=
  (dropOne (fun _ : Job=>false) (fun a=>state a.k a.j)).then_ (fst_ current prior)
theorem request:Prints src (fun a=>Fields.bits (ask a)):=by
  have k:Prints src (fun a=>tally a.k):=cursor.length_.congr (fun a=>congrArg tally (size a.k a.j))
  have h:=NativePublicNumbers.quotient_from src Job.k (fun _=>2) (fun _=>(by decide:0<(2:ℕ))) k (constant src (tally 2))
  have fields (i:Fin 2):Prints src (fun a=>tally (Counter.vars a.k (a.k/2) i)):=by
    fin_cases i
    · exact k
    · exact h
  exact frame src (by decide:2≤252) (fun a=>Counter.vars a.k (a.k/2)) (fun a=>RawTape.bits (digits a.k a.j))
    fields (cursor.congr (fun a=>(packed_bits a.k a.j).symm))
theorem resume_:Prints saved result:=by
  have flag:Prints saved answer:=fst_ answer src
  have old:Prints saved (fun a=>state a.k a.j):=(snd_ answer src).then_ (dropOne (fun _:Job=>false) (fun a=>state a.k a.j))
  have cur:Prints saved current:=old.then_ (fst_ current prior)
  have prev:Prints saved prior:=old.then_ (snd_ current prior)
  have put:=NativeDfsLeaf.MaskFile.choose (b:=fun a:Job=>bad a.k a.j) flag prev cur
  have selected:Prints saved (fun a=>best a.k (a.j+1)):=(prev.ifEmpty put prev).congr
    (fun a=>(best_succ a.k a.j a.positive).symm)
  let done_:=fun a:Job=>decide (a.j+1=2^a.k)
  let next_:=fun a:Job=>mask a.k (a.j+1)
  have move:Prints saved (fun a=>done_ a::next_ a):=
    cur.then_ (NativeDfsLeaf.MaskFile.advanced.reindex (fun a:Job=>(⟨a.k,a.j,a.live⟩:Cursor)))
  exact (move.then_ (takeBit done_ next_)).append ((move.then_ (dropOne done_ next_)).both selected)
end Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search.request
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.ModulusScan.Search.resume_

