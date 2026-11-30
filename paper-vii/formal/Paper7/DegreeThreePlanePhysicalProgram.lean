import Paper7.DegreeThreePlanePhysicalSplit
import Paper7.DegreeThreeSequenceBounds

/-! A measured word stream of literal crossbar and XOR updates. Each
instruction names actual active-bank positions. The state size counts
all retained and disabled slots, both complete incidence banks and
every remaining instruction byte. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Physical
open NativeDfsControl NativeDfsControl.Files
open scoped Classical
def xorJob (G:PhysicalGraph) (a b:Fin G.M) (ne:a≠b):PhysicalGraph.Job:=⟨slots G,a,b,ne⟩
def xorOut (G:PhysicalGraph) (a b:Fin G.M) (ne:a≠b):PhysicalGraph:=slots (xorJob G a b ne).update

inductive Script:(G:PhysicalGraph)→Type
  | done {G}:Script G
  | single {G} (a:Fin G.M) (rest:Script (Split.out ⟨G,a⟩)):Script G
  | link {G} (a b:Fin G.M) (ne:a≠b) (rest:Script (xorOut G a b ne)):Script G

namespace Script
variable {G:PhysicalGraph}
def bytes {G:PhysicalGraph}:Script G→Word
  | .done=>[]
  | .single a rest=>pair (pair [false] (tally a.val)) rest.bytes
  | .link a b _ rest=>pair (pair [true] (pair (tally a.val) (tally b.val))) rest.bytes
def count {G:PhysicalGraph}:Script G→ℕ
  | .done=>0
  | .single _ q=>q.count+1
  | .link _ _ _ q=>q.count+1
def result {G:PhysicalGraph}:Script G→PhysicalGraph
  | .done=>G
  | .single _ q=>q.result
  | .link _ _ _ q=>q.result
theorem length_le (P:Script G):P.count≤P.bytes.length:=by
  induction P with
  | done=>rfl
  | single a q ih=>simp only [count,bytes,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,List.length_cons,List.length_nil];omega
  | link a b ne q ih=>simp only [count,bytes,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,List.length_cons,List.length_nil];omega
end Script
structure State where
  G:PhysicalGraph
  prog:Script G
namespace State
def raw (p:State):Word:=pair p.G.raw p.prog.bytes
def advance (p:State):State:=match p with
  | ⟨_,.done⟩=>p
  | ⟨_,.single _ rest⟩=>⟨_,rest⟩
  | ⟨_,.link _ _ _ rest⟩=>⟨_,rest⟩
def run (p:State):ℕ→State
  | 0=>p
  | k+1=>advance (run p k)
theorem one (p:State):
    (advance p).G.N≤p.G.N+8 ∧ (advance p).G.M≤p.G.M+14 ∧ (advance p).G.L≤max p.G.L (p.G.M+14) ∧
      (advance p).prog.bytes.length≤p.prog.bytes.length ∧ (advance p).prog.count=p.prog.count-1 ∧
      (advance p).prog.result=p.prog.result:=by
  obtain ⟨g,pr⟩:=p
  cases pr <;>simp only [advance,Script.count,Script.bytes,Script.result,Split.out,xorOut,xorJob,PhysicalGraph.Job.update,slots,
    NativeDfsLeaf.Product.pair_size,Nat.add_sub_cancel,Nat.zero_sub,Nat.le_refl,and_true,true_and] <;> omega
theorem many (p:State) (k:ℕ):
    (run p k).G.N≤p.G.N+8*k ∧ (run p k).G.M≤p.G.M+14*k ∧ (run p k).G.L≤max p.G.L (p.G.M+14*k) ∧
      (run p k).prog.bytes.length≤p.prog.bytes.length ∧ (run p k).prog.count=p.prog.count-k ∧
      (run p k).prog.result=p.prog.result:=by
  induction k with
  | zero=>simp [run]
  | succ k ih=>
    obtain ⟨n,m,l,b,d,r⟩:=one (run p k)
    simp only [run];refine ⟨by omega,by omega,by omega,b.trans ih.2.2.2.1,by omega,r.trans ih.2.2.2.2.2⟩
theorem empty_ (p:State):p.prog.count=0→p.G=p.prog.result:=by
  obtain ⟨g,p⟩:=p;cases p <;>simp [Script.count,Script.result]
theorem end_ (p:State): (run p (p.prog.count+1)).G=p.prog.result:=by
  have h:=many p (p.prog.count+1)
  exact (empty_ _ (by omega)).trans h.2.2.2.2.2

theorem state_bound (p:State) (k:ℕ) (hk:k≤p.prog.count+1):
    (run p k).raw.length≤80000*(p.raw.length+1)^2:=by
  let a:=p.raw.length+1
  have start:p.G.N≤p.raw.length ∧ p.G.M≤p.raw.length ∧ p.G.L≤p.raw.length ∧ p.prog.count≤p.raw.length ∧ p.prog.bytes.length≤p.raw.length:=by
    have fields:=p.G.raw_fields;have count:=p.prog.length_le;simp only [raw,NativeDfsLeaf.Product.pair_size];omega
  have s:=many p k
  have len:(run p k).G.N+(run p k).G.M+(run p k).G.L+1≤41*a:=by dsimp [a];omega
  have bytes:(run p k).prog.bytes.length≤a:=by dsimp [a];omega
  have sq:=Nat.pow_le_pow_left len 2
  have g:=(run p k).G.raw_bound
  change (pair (run p k).G.raw (run p k).prog.bytes).length≤80000*a^2
  rw [NativeDfsLeaf.Product.pair_size];have pos:1≤a:=by dsimp [a];omega
  nlinarith
end State
end Paper7.DegreeThreeHamiltonian.PlaneCross.Physical
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Physical.State.state_bound
