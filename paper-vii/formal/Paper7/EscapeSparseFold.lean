import Paper7.EscapeSparseWords
import Paper7.EscapeSparseGraphFile

/-! The sparse evaluator traverses the row-major arc records. Its persistent
accumulator has exactly dw bits. An accepted arc invokes the actual dense
structure-table multiplier at the declared precision. -/
noncomputable section
namespace Paper7.EscapeSparse.Data
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers PermissionBridgeOrdinary
open Multiply (Vec block)
open scoped Classical

def acc (p:Data):ℕ→Vec p.d
  | 0=>p.one
  | j+1=>let old:=acc p j
         if h:j<p.arcs then
           if p.present ⟨j,h⟩ then Multiply.scalar p.T old (p.weight ⟨j,h⟩) else old
         else old

def frame (p:Data) (j:ℕ):Word:=pair p.raw (pair (tally j) (block p.w (p.acc j)))
def current (p:Data.At):Word:=p.1.frame p.2.val

theorem sizes (p:Data):p.arcs≤p.raw.length ∧ p.d*p.w≤p.raw.length:=by
  simp only [arcs,raw,NativeDfsLeaf.Product.pair_size,ReachQuery.raw,PermissionBridgeOrdinary.GraphFile.size,
    tally,List.length_replicate,Multiply.size]
  omega

set_option maxHeartbeats 1800000 in
theorem step:Computes current (fun z=>decide (z.2.val+1=z.1.arcs)::z.1.frame (z.2.val+1)):=by
  have src:Computes current current:=(copy current).computes
  have orig:Computes current (fun z=>z.1.raw):=src.first
  have count:N current (fun z=>z.2.val):=src.second.first
  have arc:Computes current atFile:=orig.both count
  have data:=arc.then_ word
  have yes:=arc.then_ present_
  let mulreq (z:Data.At):Multiply.Request:=
    ⟨z.1.w,z.1.d,z.1.wide,z.1.dim,z.1.T,z.1.acc z.2.val,z.1.weight z.2⟩
  have ins:Computes current (fun z=>(mulreq z).raw):=
    (orig.then_ (w_.reindex Sigma.fst)).both ((orig.then_ (d_.reindex Sigma.fst)).both
      ((orig.then_ (table_.reindex Sigma.fst)).both (src.second.second.both data)))
  have calculated:=ins.then_ (Multiply.file.reindex mulreq)
  have moved:Computes current (fun z=>block z.1.w (z.1.acc (z.2.val+1))):=by
    apply (Loops.choose yes calculated src.second.second).congr
    intro z;simp only [acc,dif_pos z.2.isLt,mulreq];split <;> rfl
  have inc:=plus count (const current 1)
  exact ((equals inc (orig.then_ (arcs_.reindex Sigma.fst))).append (orig.both (inc.both moved))).congr (fun _=>rfl)

theorem product:Computes raw (fun p=>block p.w (p.acc p.arcs)):=by
  have initial:Prints raw (fun p=>p.frame 0):=
    (copy raw).both ((constant raw []).both (copy raw).second.second.second.first)
  have state (p:Data) (j:ℕ) (inside:j≤p.arcs):(p.frame j).length≤6*(p.raw.length+1)^1:=by
    have z:=p.sizes
    simp only [frame,NativeDfsLeaf.Product.pair_size,Multiply.size,tally,List.length_replicate,pow_one]
    omega
  exact Loops.bounded raw _ Data.arcs frame Data.positive 6 1 state 1 1
    (fun p=>by have h:=p.sizes.1;simp only [Nat.one_mul,pow_one];omega)
    initial (copy _).second.second step

def output (p:Data):Vec p.d:=if passes p.support_.edge p.root then p.acc p.arcs else fun _=>0

theorem ordinary:Computes raw (fun p=>block p.w p.output):=by
  let query (p:Data):ReachQuery:=⟨p.support_,p.root⟩
  have prepared:Computes raw (fun p=>(query p).raw):=graph_file.both (copy raw).computes.first.second
  have test:=prepared.then_ (EscapeSparse.GraphFile.ordinary.reindex query)
  have zero_:=blank raw Data.w Data.d Data.dim w_ d_
  apply (Loops.choose test product zero_).congr
  intro p;by_cases h:passes p.support_.edge p.root <;> simp [query,output,h]

end Paper7.EscapeSparse.Data
#print axioms Paper7.EscapeSparse.Data.ordinary
