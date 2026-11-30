import Paper7.DNNFOriginalSparseEdge

/-! Data-independent postorder locations for fixed-width original bridges.
Each actual typed child in the prior compiler has exactly the address read
from the public unary/binary topology. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder
open OrdinaryFile.Writer BitStream OrdinarySource
variable {V : Type} {m : ℕ}

inductive Layout where | leaf | one (child : Layout) | two (left right : Layout)
  deriving DecidableEq

def Layout.count : Layout→ℕ
  | .leaf => 1 | .one q => q.count+1 | .two p q => p.count+q.count+1

def skeleton : Binary V→Layout
  | .leaf _ => .leaf
  | .pass _ q | .forget _ q => .one (skeleton q)
  | .join _ p q => .two (skeleton p) (skeleton q)

theorem skeleton_count (t : Binary V) : (skeleton t).count=t.size := by
  induction t <;> simp_all [skeleton,Layout.count,Binary.size]

def Layout.extend : ℕ→Layout→Layout
  | 0,t => t | n+1,t => .one (extend n t)

theorem Layout.extend_add (p q : ℕ) (t : Layout) : extend (p+q) t = extend p (extend q t) := by
  induction p with | zero => simp [extend] | succ p ih => rw [Nat.succ_add,extend,extend,ih]

theorem skeleton_wait [DecidableEq V] (n : ℕ) (t : Binary V) :
    skeleton (waitPass n t) = Layout.extend n (skeleton t) := by induction n <;> simp_all [skeleton,waitPass,Layout.extend]

theorem skeleton_drops [DecidableEq V] (xs : List V) (t : Binary V) :
    skeleton (Binary.drops xs t) = Layout.extend xs.length (skeleton t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    change skeleton (Binary.drops xs (.forget x t)) = _
    rw [ih]
    exact (Layout.extend_add xs.length 1 (skeleton t)).symm

theorem skeleton_edge [DecidableEq V] (e : V ≃ Fin m) (w : ℕ) (P : Finset V) (t : Binary V) (fit : t.bag.card≤w) :
    skeleton (paddedBridge e w P t) = .one (Layout.extend w (skeleton t)) := by
  have h : (Coordinates.listing e (t.bag \ P)).values.length≤w :=
    (Coordinates.list_length e _).le.trans ((Finset.card_le_card Finset.sdiff_subset).trans fit)
  simp [paddedBridge,skeleton,skeleton_wait,skeleton_drops,←Layout.extend_add,Nat.sub_add_cancel h]

def sourceLayout (w : ℕ) : Tree V→Layout
  | .single _ => .leaf
  | .attach p q => .two (sourceLayout w p) (.one (Layout.extend w (sourceLayout w q)))

theorem tree_skeleton [DecidableEq V] (e : V ≃ Fin m) (w : ℕ) (t : Tree V) (fit : t.bounded w) :
    skeleton (paddedTree e w t)=sourceLayout w t := by
  induction t with
  | single => rfl
  | attach p q hp hq =>
    have hw : (paddedTree e w q).bag.card≤w := (tree_bag e w q) ▸ q.width_root w fit.2
    simp [paddedTree,skeleton,sourceLayout,skeleton_edge e w _ _ hw,hp fit.1,hq fit.2]

def Layout.atIndex : Layout→ℕ→Layout
  | .leaf,_ => .leaf
  | .one q,n => if n<q.count then q.atIndex n else .one q
  | .two p q,n => if n<p.count then p.atIndex n
      else if n<p.count+q.count then q.atIndex (n-p.count) else .two p q

theorem skeleton_lookup (t : Binary V) (n : ℕ) :
    skeleton (t.sub (Binary.lookup t n).1) = (skeleton t).atIndex n := by
  induction t generalizing n with
  | leaf => rfl
  | pass x q ih =>
    by_cases less : n<q.size <;> simp [Binary.lookup,Binary.measure_spec,Binary.sub,skeleton,Layout.atIndex,skeleton_count,less,ih]
  | forget x q ih =>
    by_cases less : n<q.size <;> simp [Binary.lookup,Binary.measure_spec,Binary.sub,skeleton,Layout.atIndex,skeleton_count,less,ih]
  | join x p q hp hq =>
    by_cases left : n<p.size <;> by_cases middle : n<p.size+q.size <;>
      simp [Binary.lookup,Binary.measure_spec,Binary.sub,skeleton,Layout.atIndex,skeleton_count,left,middle,hp,hq]

def Layout.delta : Layout→Bool→Option ℕ
  | .leaf,_ => none | .one _,_ => some 1
  | .two _ q,side => some (if side then 1 else q.count+1)

theorem child_shift [DecidableEq V] (t : Binary V) (i : Fin t.size) (j : (t.nodeAt i).Occ) (sm) :
    (t.childAt i j sm).val + (t.nodeAt i).code (t.nodeAt i).top =
      i.val + (t.nodeAt i).code j := by
  let pos := (Binary.lookup t i.val).1
  obtain ⟨k,off⟩ := Binary.interval t pos
  have x := off j
  have r := off (t.sub pos).top
  rw [Binary.put_top] at r
  have idx : t.code pos=i.val := Binary.lookup_code t i.val i.isLt
  change (Binary.rawCode t (t.put pos j)).1 + (t.sub pos).code (t.sub pos).top = i.val + (t.sub pos).code j
  rw [(Binary.raw_code ..).1,x]
  omega

theorem step_delta {N : ℕ} (q : Binary V) (i : Fin N) (take : (j : q.Occ)→q.code j<q.code q.top→Fin i.val)
    (addr : ∀ j h,(take j h).val+q.code q.top=i.val+q.code j) (side : Bool) :
    (stepChild (i := i) (Binary.generate q take) side).map Fin.val =
      ((skeleton q).delta side).map (fun off => i.val-off) := by
  cases q with
  | leaf => rfl
  | pass z q =>
    have A := addr (some q.top) (q.code_lt _)
    have S := q.code_top
    change (take (some q.top) _).val+q.size=i.val+q.code q.top at A
    change some (take (some q.top) (q.code_lt _)).val=some (i.val-1)
    congr 1
    omega
  | forget z q =>
    have A := addr (some q.top) (q.code_lt _)
    have S := q.code_top
    change (take (some q.top) _).val+q.size=i.val+q.code q.top at A
    change some (take (some q.top) (q.code_lt _)).val=some (i.val-1)
    congr 1
    omega
  | join z p q =>
    have hl : (Binary.join z p q).code (some (.inl p.top)) < (Binary.join z p q).code (Binary.join z p q).top := by
      have hp := p.code_lt p.top
      change p.code p.top<p.size+q.size
      omega
    have hr : (Binary.join z p q).code (some (.inr q.top)) < (Binary.join z p q).code (Binary.join z p q).top := by
      have hq := q.code_lt q.top
      change p.size+q.code q.top<p.size+q.size
      omega
    have L := addr (some (.inl p.top)) hl
    have R := addr (some (.inr q.top)) hr
    have lp := p.code_top
    have rp := q.code_top
    change (take _ hl).val+(p.size+q.size)=i.val+p.code p.top at L
    change (take _ hr).val+(p.size+q.size)=i.val+(p.size+q.code q.top) at R
    cases side
    · change some (take _ hl).val = some (i.val-((skeleton q).count+1))
      rw [skeleton_count]
      congr 1
      omega
    · change some (take _ hr).val = some (i.val-1)
      congr 1
      omega

theorem indexed_child [DecidableEq V] (e : V ≃ Fin m) (t : Binary V) (i : Fin t.size) (side : Bool) :
    (stepChild (i := i) ((Binary.orderedRecords e t).step i) side).map Fin.val =
      (((skeleton t).atIndex i.val).delta side).map (fun off => i.val-off) := by
  rw [←skeleton_lookup t i.val]
  exact step_delta (t.nodeAt i) i (t.childAt i) (child_shift t i) side

end Paper7.DNNF.OrdinaryTree.SparseOrder
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.tree_skeleton
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.indexed_child
