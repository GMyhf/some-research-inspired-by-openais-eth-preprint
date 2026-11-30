import SharpFlowerQueueCodec
import SharpFlowerScanBudget

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask)
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure PreparedRank (k : ℕ) where
  current : CurrentCodec k
  fuel_pos : 0<current.fuel
  m_pos : 0<current.M
  rows_pos : 0<current.request.rawRows.normal.length

namespace PreparedRank
variable {k : ℕ}
def rows (x : PreparedRank k) := x.current.request.rawRows.normal
def w (x : PreparedRank k) : ℕ := (records x.rows).length+x.current.M^k+1
def scan (x : PreparedRank k) : ScanInput k := by
  have len : x.rows.length≤(records x.rows).length := by
    rw [records_len]
    have h := Nat.mul_le_mul_left x.rows.length (show 1≤2*(2*x.current.vars)+1 by omega)
    simpa using h
  have big : x.w<2^x.w := Nat.lt_two_pow_self
  exact ⟨2*x.current.vars,x.current.M,x.w,x.rows,x.rows_pos,
    (show x.rows.length≤x.w by unfold w;omega).trans_lt big,x.m_pos,
    (show x.current.M^k≤x.w by unfold w;omega).trans_lt big⟩

def winner (x : PreparedRank k) : WinnerBranch k := ⟨x.scan,x.current.fuel⟩

theorem request (k : ℕ) :
    Prints (fun x : PreparedRank k=>x.current.prepared) (fun x=>x.winner.source) := by
  let s := fun x : PreparedRank k=>x.current.prepared
  have q : Prints s (fun x=>pair [true] (pair x.current.header (pair x.current.compactFrame x.current.tail_))) := by
    apply (copy s).congr
    intro x
    simp only [s,CurrentCodec.prepared,if_neg x.fuel_pos.ne']
  have hdr : Prints s (fun x=>pair (tally x.current.vars) (tally x.current.M)) := q.second.first
  have rows_ : Prints s (fun x=>records x.rows) := q.second.second.first.second
  have f : Prints s (fun x=>tally x.current.fuel) := q.second.second.first.first
  have power : Prints s (fun x=>tally (x.current.M^k)) := by
    apply (Files.term s (by decide:1≤252) (fun x (_ : Fin 1)=>x.current.M)
      (fun _=>hdr.second) (positionPower (.var 0) k)).congr
    intro x
    rw [position_power_eval]
    rfl
  have ww : Prints s (fun x=>tally x.w) := by
    let v := fun x : PreparedRank k => (![(records x.rows).length,x.current.M^k] : Fin 2→ℕ)
    have vars (i : Fin 2) : Prints s (fun x=>tally (v x i)) := by
      fin_cases i
      · exact rows_.length_
      · exact power
    apply (Files.term s (by decide:2≤252) v vars
      (((Term.var 0).plus (.var 1)).plus (.constant 1))).congr
    intro x
    rfl
  have zero : Prints s (fun x=>mask x.w 0) := by
    apply (ww.then_ (substitute _ (fun _=>[false]))).congr
    intro x
    rw [←List.map_eq_flatMap]; simp [tally,mask,Paper7.NativeBinary.low_zero]
  have slots : Prints s (fun x=>tally (2*x.current.vars)) := by
    apply (Files.term s (by decide : 1≤252) (fun x (_ : Fin 1)=>x.current.vars)
      (fun _=>hdr.first) ((Term.var 0).plus (.var 0))).congr
    intro x
    simp [Term.plus,Term.eval,Bin.eval,Nat.two_mul]
  exact f.both (slots.both (hdr.second.both (zero.both rows_)))

/-- Actual positive, nonempty current frame is passed to the source
width/heart/numeric selector. The width used for the incidence accumulator
is physically printed, not threaded as a hidden header input. -/
theorem actual_classify (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ T W : PreparedRank k→ℕ, ∀ x : PreparedRank k,
      ∃ t≤T x, FileCall.Returns Z o (Fields.word x.current.prepared)
        (Fields.word x.winner.report) t (W x) := by
  obtain ⟨D,d,C,c,A,a,K,e,S,R,go⟩ := WinnerBranch.actual_from_ranked_rows k
  obtain ⟨Z,o,B,b,send⟩ := forward (request k) D d
  let R₀ (x : PreparedRank k) := B*(x.current.prepared.length+1)^b
  let cap (x : PreparedRank k) :=
    C*(x.winner.source.length+(x.scan.state x.scan.limit).length+1)^c
  let pre (x : PreparedRank k) := A*(x.scan.body.length+1)^a
  let fix (x : PreparedRank k) :=
    K*((x.scan.state 0).length+(x.scan.state x.scan.limit).length+1)^e
  let ticks (x : PreparedRank k) := Paper7.NativeDfsControl.Exchange.Controller.spent x.scan.state (S x.scan) x.scan.limit
  let lim (x : PreparedRank k) := Paper7.NativeDfsControl.Exchange.Controller.spaceAt x.scan.state (R x.scan) x.scan.limit
  refine ⟨Z,o,fun x=>R₀ x+1+cap x+pre x+1+fix x+ticks x,
    fun x=>max (R₀ x) (cap x+max (pre x) (max (fix x) (lim x))),?_⟩
  intro x
  obtain ⟨u,hu,ret⟩ := go x.winner x.fuel_pos
  obtain ⟨t,ht,ans⟩ := send x (Fields.word x.winner.report) u _ ret
  refine ⟨t,?_,ans⟩
  change u≤cap x+pre x+1+fix x+ticks x at hu
  change t≤R₀ x+1+u at ht
  change t≤R₀ x+1+cap x+pre x+1+fix x+ticks x
  omega

end PreparedRank
#print axioms PreparedRank.actual_classify
end ETHSharpOuter.SparseDfs.Flower



