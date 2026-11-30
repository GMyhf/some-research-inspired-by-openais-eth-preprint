import SharpFlowerBitmapEqual

noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (choose)

def laneState {n : ℕ} (h : Finset (Fin n)) (rows : List (Finset (Fin n))) (seen : Bool) : Word :=
  pair (bits h) (pair (records rows) [seen])

structure LaneTick where
  row : Row
  suffix : List (Finset (Fin row.n))
  found : Bool

def LaneTick.input (x : LaneTick) : Word := false::laneState x.row.H (x.row.C::x.suffix) x.found
def LaneTick.output (x : LaneTick) : Word :=
  x.suffix.isEmpty::laneState x.row.H x.suffix (x.found || decide (x.row.H=x.row.C))

theorem actual_lane_tick : Prints LaneTick.input LaneTick.output := by
  let src := LaneTick.input
  have p : Prints src (fun x => pair (bits x.row.H)
    (pair (pair (bits x.row.C) (records x.suffix)) [x.found])) := dropOne _ _
  have body : Prints src (fun x=>x.row.input) := p.first.both p.second.first.first
  have already : Prints src (fun x=>[x.found]) := p.second.second
  have seen := choose already (constant src [true]) (body.then_ (actual_mask_equality.reindex LaneTick.row))
  have tail_ := p.second.first.second
  have flag : Prints src (fun x=>[x.suffix.isEmpty]) := by
    apply (tail_.ifEmpty (constant src [true]) (constant src [false])).congr
    intro x
    cases x.suffix with
    | nil=>rfl
    | cons C Cs =>
      change (if (Fields.unary (bits C).length ++ (bits C ++ records Cs)).length=0 then [true] else [false]) = _
      simp [Fields.unary]
  apply (flag.append (p.first.both (tail_.both seen))).congr
  intro x
  cases h:x.found <;> simp [LaneTick.output,laneState,h]

structure LaneQuery where
  n : ℕ
  H : Finset (Fin n)
  rows : List (Finset (Fin n))
  positive : 0<rows.length

namespace LaneQuery

def live (x : LaneQuery) (j : ℕ) : Word :=
  laneState x.H (x.rows.drop j) (decide (x.H∈x.rows.take j))

def tick (x : LaneQuery) (j : ℕ) (h : j<x.rows.length) : LaneTick :=
  ⟨⟨x.n,x.H,x.rows[j]⟩,x.rows.drop (j+1),decide (x.H∈x.rows.take j)⟩

theorem event (x : LaneQuery) (j : ℕ) (h : j<x.rows.length) :
    (x.tick j h).input=false::x.live j ∧
    (x.tick j h).output=decide (x.rows.length ≤ j+1)::x.live (j+1) := by
  have stop : (x.rows.drop (j+1)).isEmpty=decide (x.rows.length ≤ j+1) := by
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq,List.drop_eq_nil_iff]
  have ok : (decide (x.H∈x.rows.take j) || decide (x.H=x.rows[j]))=decide (x.H∈x.rows.take (j+1)) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    symm
    conv_lhs => rw [List.take_succ_eq_append_getElem h]
    rw [List.mem_append,List.mem_singleton]
  constructor
  · unfold tick LaneTick.input live
    rw [List.drop_eq_getElem_cons h]
  · change (x.rows.drop (j+1)).isEmpty::laneState x.H (x.rows.drop (j+1))
      (decide (x.H∈x.rows.take j) || decide (x.H=x.rows[j]))=_
    rw [stop,ok]
    rfl

end LaneQuery

/-- A bounded ordinary membership scan over compact rows. It tests the
complete decoded mask against every physical row and carries one OR bit. -/
theorem actual_mask_membership :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K e : ℕ, ∀ x : LaneQuery,
      let T := fun j=>A*((false::x.live j).length+1)^a
      let F := K*((x.live 0).length+(x.live x.rows.length).length+1)^e
      ∃ t≤F+spent x.live T x.rows.length,
        FileCall.Returns Z o (Fields.word (x.live 0)) (Fields.word (x.live x.rows.length)) t
          (max F (spaceAt x.live T x.rows.length)) := by
  classical
  obtain ⟨D,d,A,a,go⟩ := actual_lane_tick.returns
  obtain ⟨Z,o,K,e,loop_⟩ := original D d
  refine ⟨Z,o,A,a,K,e,?_⟩
  intro x
  let n := x.rows.length
  let T (j : ℕ) := A*((false::x.live j).length+1)^a
  have one (j : ℕ) (h:j<n) : ∃ t≤T j,
      FileCall.Returns D d (Fields.word (false::x.live j))
        (Fields.word (decide (n≤j+1)::x.live (j+1))) t (T j) := by
    obtain ⟨t,ht,ret⟩ := go (x.tick j h)
    rw [(x.event j h).1] at ht ret
    rw [(x.event j h).2] at ret
    exact ⟨t,ht,space_mono ret ht⟩
  let u j := if h:j<n then (one j h).choose else 0
  have r : Runs D d n x.live u T (fun j=>decide (n≤j)) := by
    refine ⟨by simp [n,x.positive.ne'],by simp,?_⟩
    intro j h
    exact ⟨by simp [Nat.not_le_of_lt h],by simpa only [u,dif_pos h] using (one j h).choose_spec.2⟩
  obtain ⟨t,ht,ret⟩ := loop_ n x.live u T _ r
  refine ⟨t,ht.trans (Nat.add_le_add_left (ETHSharpOuter.PhysicalGreedy.spent_mono _ (fun j h=>?_)) _),ret⟩
  simpa only [u,dif_pos h] using (one j h).choose_spec.1

#print axioms actual_mask_membership
end ETHSharpOuter.SparseDfs.Flower


