import SharpFlowerCollectOne
import SharpFlowerWinnerBranch

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask size)

structure RawScanStep where
  c : CollectOne
  todo : List (Finset (Fin c.row.row.n))

def rawState {n : ℕ} (H : Finset (Fin n)) (target : ℕ)
    (todo left right : List (Finset (Fin n))) : Word :=
  pair (bits H) (pair (tally target) (pair (records todo) (pair (records left) (records right))))

def RawScanStep.before_ (z : RawScanStep) : Word :=
  false::rawState z.c.row.row.H z.c.row.target (z.c.row.row.C::z.todo) z.c.left z.c.right

def RawScanStep.after_ (z : RawScanStep) : Word :=
  z.todo.isEmpty::rawState z.c.row.row.H z.c.row.target z.todo
    (RawChildRow z.c.row false++z.c.left) (RawChildRow z.c.row true++z.c.right)

def RawScanStep.clean (z : RawScanStep) : Prop := z.c.row.width=0

private theorem records_nil {n : ℕ} (x : List (Finset (Fin n))) : records x=[] ↔ x=[] := by
  cases x with
  | nil => simp [records]
  | cons v q =>
    change Fields.unary (bits v).length ++ (bits v ++ records q)=[] ↔ _
    simp [Fields.unary]

theorem actual_raw_scan_step :
    Prints (fun z : {z : RawScanStep // z.clean}=>z.1.before_) (fun z=>z.1.after_) := by
  let src := fun z : {z : RawScanStep // z.clean}=>z.1.before_
  have f : Prints src (fun z=>pair (bits z.1.c.row.row.H) (pair (tally z.1.c.row.target)
      (pair (pair (bits z.1.c.row.row.C) (records z.1.todo))
        (pair (records z.1.c.left) (records z.1.c.right))))) := dropOne _ _
  have zero : Prints src (fun z=>mask z.1.c.row.width z.1.c.row.prev) := by
    apply (constant src []).congr
    intro z
    have h : (mask z.1.c.row.width z.1.c.row.prev).length=0 := (size ..).trans z.2
    exact (List.length_eq_zero_iff.mp h).symm
  have a : Prints src (fun z=>z.1.c.input) :=
    ((f.first.both f.second.second.first.first).both (f.second.first.both zero)).both f.second.second.second
  have got := a.then_ (actual_collect_one.reindex (fun z : {z : RawScanStep // z.clean}=>z.1.c))
  have todo := f.second.second.first.second
  have flag : Prints src (fun z=>[z.1.todo.isEmpty]) := by
    apply (todo.ifEmpty (constant src [true]) (constant src [false])).congr
    intro z
    cases z.1.todo <;> simp [List.length_eq_zero_iff,records_nil]
  exact flag.append (f.first.both (f.second.first.both (todo.both got)))

structure RawScan where
  n : ℕ
  H : Finset (Fin n)
  target : ℕ
  rows : List (Finset (Fin n))
  positive : 0<rows.length
  units : List (Finset (Fin n))

namespace RawScan

abbrev row (x : RawScan) (C : Finset (Fin x.n)) : ScoredRow := ⟨⟨x.n,x.H,C⟩,x.target,0,0⟩
def acc (x : RawScan) (right : Bool) (j : ℕ) : List (Finset (Fin x.n)) :=
  ((x.rows.take j).reverse.flatMap (fun C=>RawChildRow (x.row C) right)) ++
    (if right then x.units else [x.H])
def state (x : RawScan) (j : ℕ) : Word :=
  rawState x.H x.target (x.rows.drop j) (x.acc false j) (x.acc true j)
def tick (x : RawScan) (j : ℕ) (h : j<x.rows.length) : {z : RawScanStep // z.clean} :=
  ⟨⟨⟨x.row x.rows[j],x.acc false j,x.acc true j⟩,x.rows.drop (j+1)⟩,rfl⟩

theorem exact_event (x : RawScan) (j : ℕ) (h : j<x.rows.length) :
    (x.tick j h).1.before_ = false::x.state j ∧
    (x.tick j h).1.after_ = decide (x.rows.length≤j+1)::x.state (j+1) := by
  have next (b : Bool) : x.acc b (j+1)=RawChildRow (x.row x.rows[j]) b++x.acc b j := by
    simp only [acc,List.take_succ_eq_append_getElem h,List.reverse_append,List.reverse_singleton,
      List.flatMap_append,List.flatMap_singleton,List.append_assoc]
  have flag : (x.rows.drop (j+1)).isEmpty = decide (x.rows.length≤j+1) := by
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq,List.drop_eq_nil_iff]
  constructor
  · unfold tick RawScanStep.before_ state
    rw [List.drop_eq_getElem_cons h]
  · change (x.rows.drop (j+1)).isEmpty::rawState x.H x.target (x.rows.drop (j+1))
      (RawChildRow (x.row x.rows[j]) false++x.acc false j)
      (RawChildRow (x.row x.rows[j]) true++x.acc true j)=_
    rw [flag,←next,←next]
    rfl

end RawScan

/-- Ordinary streaming collection of both lists; the heart is already
in the initial left list. The right units are currently supplied. -/
theorem actual_raw_collector :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K e : ℕ, ∀ x : RawScan,
      let T := fun j=>A*((false::x.state j).length+1)^a
      let fixed := K*((x.state 0).length+(x.state x.rows.length).length+1)^e
      ∃ t≤fixed+spent x.state T x.rows.length,
        FileCall.Returns Z o (Fields.word (x.state 0)) (Fields.word (x.state x.rows.length)) t
          (max fixed (spaceAt x.state T x.rows.length)) := by
  classical
  obtain ⟨D,d,A,a,go⟩ := actual_raw_scan_step.returns
  obtain ⟨Z,o,K,e,loop_⟩ := original D d
  refine ⟨Z,o,A,a,K,e,?_⟩
  intro x
  let n := x.rows.length
  let T (j : ℕ) := A*((false::x.state j).length+1)^a
  have ready (j : ℕ) (h : j<n) : ∃ t≤T j,
    FileCall.Returns D d (Fields.word (false::x.state j))
      (Fields.word (decide (n≤j+1)::x.state (j+1))) t (T j) := by
    obtain ⟨t,ht,ret⟩ := go (x.tick j h)
    rw [(x.exact_event j h).1] at ht ret
    rw [(x.exact_event j h).2] at ret
    exact ⟨t,ht,space_mono ret ht⟩
  let step j := if h:j<n then (ready j h).choose else 0
  have r : Runs D d n x.state step T (fun j=>decide (n≤j)) := by
    refine ⟨by simp [n,x.positive.ne'],by simp,?_⟩
    intro j h
    exact ⟨by simp [Nat.not_le_of_lt h],by simpa only [step,dif_pos h] using (ready j h).choose_spec.2⟩
  obtain ⟨t,ht,ret⟩ := loop_ n x.state step T _ r
  refine ⟨t,ht.trans (Nat.add_le_add_left (ETHSharpOuter.PhysicalGreedy.spent_mono _ (fun j h=>?_)) _),ret⟩
  simpa only [step,dif_pos h] using (ready j h).choose_spec.1

#print axioms actual_raw_collector
end ETHSharpOuter.SparseDfs.Flower


