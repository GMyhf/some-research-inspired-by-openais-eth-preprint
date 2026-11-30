import Paper7.NativeDfsChildNames
import Paper7.NativeGraphPrefixSweep

/-! The increasing names of the new edges and the inherited vertices
are the actual counts of successful tests before their positions in
the concatenation of the two parent orders. -/
noncomputable section
namespace Paper7.NativeDfsNetwork
open NativePhysicalSlots PermissionExposedCompactRank

def joined (l:Fin V→Bool) (r:Fin W→Bool) (j:ℕ):Bool:=
  if j<V then extendFlags l j else extendFlags r (j-V)

theorem rank_left (l:Fin V→Bool) (r:Fin W→Bool) (i:ℕ) (h:i≤V):
    rank (joined l r) i=rank (extendFlags l) i:=
  NativeGraphTrial.rank_congr _ _ _ (fun _ ht=>if_pos (ht.trans_le h))

theorem rank_right (l:Fin V→Bool) (r:Fin W→Bool) (i:ℕ):
    rank (joined l r) (V+i)=(slots l).length+rank (extendFlags r) i:=by
  induction i with
  | zero=>simpa only [Nat.add_zero] using (rank_left l r V le_rfl).trans (rank_counted l)
  | succ i ih=>
    rw [Nat.add_succ,step,ih,step (extendFlags r),joined,if_neg (by omega : ¬V+i<V),Nat.add_sub_cancel_left,Nat.add_assoc]

theorem total_rank (l:Fin V→Bool) (r:Fin W→Bool):
    rank (joined l r) (V+W)=(slots l).length+(slots r).length:=by rw [rank_right,rank_counted]

theorem rank_of_name (tag:Fin V→Fin G) (g:Fin G) (p:{i:Fin V//tag i=g}):
    rank (extendFlags (flag tag g)) p.val.val=(number tag g p).val:=by
  have at_:=rank_ordinal (flag tag g) (number tag g p)
  rw [show physical (flag tag g) (number tag g p)=p.val from congrArg Subtype.val ((number tag g).symm_apply_apply p)] at at_
  exact at_

def key (r:Fin V→Fin G) (c:Fin W→Fin G) (g:Fin G):
    ({v:Fin V//r v=g}⊕{w:Fin W//c w=g})→ℕ:=Sum.elim (fun v=>v.val.val) (fun w=>V+w.val.val)

theorem rank_old (r:Fin V→Fin G) (c:Fin W→Fin G) (g:Fin G)
    (p:{v:Fin V//r v=g}⊕{w:Fin W//c w=g}):
    rank (joined (flag r g) (flag c g)) (key r c g p)=(oldNumber r c g p).val:=by
  cases p with
  | inl v=>exact (rank_left _ _ v.val.val v.val.isLt.le).trans (rank_of_name r g v)
  | inr w=>
    change rank _ (V+w.val.val)=_
    rw [rank_right,rank_of_name c g w]
    rfl

theorem rank_half (x:Fin E→Fin V) (y:Fin E→Fin W) (r:Fin V→Fin G) (c:Fin W→Fin G) (g:Fin G)
    (h:{i:Fin E//r (x i)=g}⊕{j:Fin E//c (y j)=g}):
    rank (joined (flag (r∘x) g) (flag (c∘y) g)) (key (r∘x) (c∘y) g h)=(halfNumber x y r c g h).val:=
  rank_old (r∘x) (c∘y) g h
end Paper7.NativeDfsNetwork
#print axioms Paper7.NativeDfsNetwork.rank_half
