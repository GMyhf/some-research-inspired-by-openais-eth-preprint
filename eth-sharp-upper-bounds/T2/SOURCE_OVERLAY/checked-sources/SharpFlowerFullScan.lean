import SharpFlowerScanStep
import PhysicalGreedyRanked

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Paper7.NativeDfsLeaf.MaskFile (mask)
open ETHSharpOuter.PhysicalGreedy (bestAfter)

structure ScanInput (k : ℕ) where
  n : ℕ
  M : ℕ
  w : ℕ
  rows : List (Finset (Fin n))
  positive : 0<rows.length
  fits : rows.length<2^w
  mp : 0<M
  power_fit : M^k<2^w

namespace ScanInput
variable {k : ℕ}
def cap (x : ScanInput k) : ℕ := (x.n+1)^k
theorem cap_pos (x : ScanInput k) : 0<x.cap := Nat.pow_pos (Nat.succ_pos _)
def limit (x : ScanInput k) : ℕ := (k+1)*x.cap
theorem limit_pos (x : ScanInput k) : 0<x.limit := Nat.mul_pos (Nat.succ_pos _) x.cap_pos

def body (x : ScanInput k) : Word :=
  pair (tally x.n) (pair (tally x.M) (pair (mask x.w 0) (records x.rows)))

def coord (x : ScanInput k) (j : ℕ) : Position :=
  ⟨j/x.cap,j%x.cap,x.cap,x.body,x.cap_pos,Nat.mod_lt _ x.cap_pos⟩

theorem next (x : ScanInput k) (j : ℕ) : (x.coord j).next=x.coord (j+1) := by
  have r (a : ℕ) : (x.coord a).ordinal=a := by
    change a/x.cap*x.cap+a%x.cap=a
    rw [Nat.mul_comm,Nat.div_add_mod]
  have s := next_ordinal (x.coord j)
  rw [r] at s
  have part := ordinal_split ((x.coord j).next)
  rw [s] at part
  have unchanged : ((x.coord j).next).radixPower=x.cap ∧ ((x.coord j).next).rows=x.body := by
    simp only [Position.next]
    split <;> exact ⟨rfl,rfl⟩
  rw [unchanged.1] at part
  cases p : (x.coord j).next
  simp only [p] at part unchanged
  simp [coord,←part.1,←part.2,←unchanged.1,←unchanged.2]

theorem width (x : ScanInput k) (j : ℕ) :
    k < (x.coord j).width ↔ x.limit≤j := by
  change k+1≤j/x.cap ↔ (k+1)*x.cap≤j
  exact Nat.le_div_iff_mul_le x.cap_pos

def query (x : ScanInput k) (j : ℕ) : Query :=
  ⟨x.n,heart k ⟨j%x.cap,x.n⟩,j/x.cap,x.w,x.rows,x.positive,x.fits⟩

def cost (x : ScanInput k) (j : ℕ) : ℕ :=
  let q := x.query j
  if q.H.Nonempty ∧ q.H.card<q.target ∧ x.M^(q.target-q.H.card)≤q.rows.countP q.ok then
    q.target*(k+1)+(k-q.H.card) else (k+1)*(k+1)

def incumbent (x : ScanInput k) (j : ℕ) : ℕ × ℕ :=
  bestAfter x.cost ((k+1)*(k+1)) j

def winner (x : ScanInput k) (j : ℕ) : Word :=
  pair (tally (x.incumbent j).1) (tally (x.incumbent j).2)

def state (x : ScanInput k) (j : ℕ) : Word := pair (x.coord j).input (x.winner j)

def makeStep (x : ScanInput k) (j : ℕ) (hj : j<x.limit) : ScanStep k := by
  let q:=x.query j
  have small : q.target≤k := by
    have h := mt (x.width j).mp (Nat.not_le_of_lt hj)
    exact Nat.le_of_not_gt h
  let d : Fin (k+1) := ⟨q.target-q.H.card,by omega⟩
  let a : Entry d.val := ⟨⟨q,x.M,rfl,(Nat.pow_le_pow_right x.mp (by change q.target-q.H.card≤k;omega)).trans_lt x.power_fit⟩,
    tally j,tally (x.incumbent j).1,(x.incumbent j).2⟩
  exact ⟨⟨⟨d,a⟩,j%x.cap,Nat.mod_lt _ x.cap_pos,rfl⟩,
    congrArg tally (by change j=j/x.cap*x.cap+j%x.cap;rw [Nat.mul_comm,Nat.div_add_mod])⟩

theorem step_eq (x : ScanInput k) (j : ℕ) (hj : j<x.limit) :
    (x.makeStep j hj).state=x.state j ∧
    (x.makeStep j hj).after_=decide (x.limit≤j+1)::x.state (j+1) := by
  let s:=x.makeStep j hj
  have pos : s.pos=x.coord j := rfl
  refine ⟨rfl,?_⟩
  change decide (k<s.pos.next.width)::pair s.pos.next.input (mixedResult k s.r.entry)=_
  rw [pos,x.next]
  have b : decide (k<(x.coord (j+1)).width)=decide (x.limit≤j+1) := Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using x.width (j+1))
  rw [b]
  have res : mixedResult k s.r.entry=x.winner (j+1) := by
    change (if x.cost j < (x.incumbent j).2 then pair (tally j) (tally (x.cost j))
      else pair (tally (x.incumbent j).1) (tally (x.incumbent j).2))=_
    by_cases h:x.cost j<(bestAfter x.cost ((k+1)*(k+1)) j).2 <;> simp [winner,incumbent,bestAfter,h]
  rw [res]
  rfl

end ScanInput

/-- One fixed controller runs the real rank-to-heart-to-score update at
every single legal numeric position, with no prepared heart list. -/
theorem actual_full_scan (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ K e : ℕ,
    ∃ T W : ScanInput k → ℕ → ℕ, ∀ x : ScanInput k,
      let fixed := K*((x.state 0).length+(x.state x.limit).length+1)^e
      ∃ u≤fixed+spent x.state (T x) x.limit,
        FileCall.Returns Z o (Fields.word (x.state 0)) (Fields.word (x.state x.limit)) u
          (max fixed (spaceAt x.state (W x) x.limit)) := by
  classical
  obtain ⟨D,d,C,c,T,W,step_⟩ := actual_scan_step k
  obtain ⟨Z,o,K,e,loop_⟩ := original D d
  let cost (s : ScanStep k) :=
    C*((false::s.state).length+(mixedResult k s.r.entry).length+1)^c
  refine ⟨Z,o,K,e,
    fun x j=>if h:j<x.limit then cost (x.makeStep j h)+T (x.makeStep j h) else 0,
    fun x j=>if h:j<x.limit then cost (x.makeStep j h)+W (x.makeStep j h) else 0,?_⟩
  intro x
  let flag := fun j=>decide (x.limit≤j)
  have one (j : ℕ) (hj : j<x.limit) :
      ∃ t ≤ cost (x.makeStep j hj)+T (x.makeStep j hj),
        FileCall.Returns D d (Fields.word (false::x.state j))
          (Fields.word (flag (j+1)::x.state (j+1))) t
          (cost (x.makeStep j hj)+W (x.makeStep j hj)) := by
    obtain ⟨t,ht,ret⟩ := step_ (x.makeStep j hj)
    rw [(x.step_eq j hj).1,(x.step_eq j hj).2] at ret
    exact ⟨t,ht,ret⟩
  let t j := if h:j<x.limit then (one j h).choose else 0
  let w j := if h:j<x.limit then cost (x.makeStep j h)+W (x.makeStep j h) else 0
  have r : Runs D d x.limit x.state t w flag := by
    refine ⟨by simp [flag,x.limit_pos.ne'],by simp [flag],?_⟩
    intro j hj
    exact ⟨by simp [flag,not_le.mpr hj],by simpa only [t,w,dif_pos hj] using (one j hj).choose_spec.2⟩
  obtain ⟨u,hu,ret⟩ := loop_ x.limit x.state t w flag r
  refine ⟨u,hu.trans (Nat.add_le_add_left (ETHSharpOuter.PhysicalGreedy.spent_mono _ (fun j hj=>?_)) _),ret⟩
  simpa only [t,dif_pos hj] using (one j hj).choose_spec.1

#print axioms actual_full_scan
end ETHSharpOuter.SparseDfs.Flower



