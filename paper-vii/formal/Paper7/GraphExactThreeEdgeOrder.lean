import Paper7.FinitePrecisionStreamHamiltonian
import Mathlib.Data.List.NodupEquivFin

/-! Chronological finite names for exactly the supported edges, obtained
by scanning the given adjacency matrix. No finite equivalence is supplied. -/
namespace Paper7.GraphExactThree.Graph
open PermanentEncoding GraphEdgeLists
variable {N : ℕ} (G : Fin N→Fin N→Bool)

theorem out_distinct (v:Fin N):(out G v).Nodup:=by
  apply List.Nodup.filterMap _ (List.nodup_finRange _)
  intro a b e ha hb
  split at ha <;> simp only [Option.mem_some_iff,Option.not_mem_none] at ha
  split at hb <;> simp only [Option.mem_some_iff,Option.not_mem_none] at hb
  exact congrArg (dst G) (ha.trans hb.symm)

theorem distinct:(all G).Nodup:=by
  apply List.nodup_flatMap.mpr
  refine ⟨fun v _=>out_distinct G v,(List.nodup_finRange N).imp ?_⟩
  intro a b ab e ha hb
  exact ab (((mem_out G a e).mp ha).symm.trans ((mem_out G b e).mp hb))

def rank:Edge G≃Fin (all G).length:=
  (List.Nodup.getEquivOfForallMemList _ (distinct G) (mem_all G)).symm

theorem rank_lookup (i:Fin (all G).length):(rank G).symm i=(all G).get i:=rfl
theorem rank_value (e:Edge G):(rank G e).val=@List.idxOf _ instBEqOfDecidableEq e (all G):=by
  have h:=List.get_idxOf (distinct G) (rank G e)
  have w:(all G).get (rank G e)=e:=(rank G).symm_apply_apply e
  rw [w] at h;exact h.symm

def full (_ _ : Fin N):Bool:=true

def pair : Edge (@full N)≃Fin N×Fin N where
  toFun:=Subtype.val
  invFun x:=⟨x,rfl⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem full_count:(all (@full N)).length=N*N:=by
  have eq:=Fintype.card_congr ((rank (@full N)).symm.trans (pair (N:=N)))
  simpa using eq

variable (root:Fin N) (k:ℕ)
abbrev circuit:=LinearHamiltonian.compile (k:=k) (src G) (dst G) (out G) (incoming G) root (all G)
abbrev raw:=LinearHamiltonian.Raw (src G) (dst G) (out G) (incoming G) root (all G) k
abbrev base:=LinearHamiltonian.base (src G) (dst G) (out G) (incoming G) root (all G) k
def count:ℕ:=(all G).length+N*k+(circuit G root k).length
def name:raw G root k≃Fin (count G root k):=
  (((SerializedHamiltonian.names (N:=N) (k:=k) (rank G)).sumCongr (Equiv.refl _)).trans finSumFinEquiv)
def numeric:=DefinitionalCNF.rename (name G root k) (base G root k)

theorem numeric_width:∀c∈numeric G root k,c.length≤3:=by
  intro c hc
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hc
  simpa using (TruthCNF.output_size (circuit G root k).body (circuit G root k).output).2 b hb

end Paper7.GraphExactThree.Graph
#print axioms Paper7.GraphExactThree.Graph.rank
#print axioms Paper7.GraphExactThree.Graph.numeric_width
