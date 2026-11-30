import Paper7.GraphExactThreeClonePrinter
import Paper7.GraphExactThreeFamily

/-! Adjacency-derived vertex-clock, edge and register addresses and the full
chronological formula. All address comparisons and emitted copied clauses
are bounded in the size of the same source verifier. -/
namespace Paper7.GraphExactThree.Graph
open NumberWork GraphEdgeLists PermanentEncoding DefinitionalCNF PermissionDiagonalOrder
variable {N:ℕ} (G:Fin N→Fin N→Bool) (root:Fin N) (k:ℕ)

def rankFin (e:Edge G):Run (Fin (all G).length):=
  let z:=rankScan e (all G)
  ⟨⟨z.value,by change (rankScan e _).value<_;rw [(rankScan_spec ..).1,←rank_value G e];exact (rank G e).isLt⟩,z.work⟩
theorem rankFin_spec (e:Edge G):(rankFin G e).value=rank G e ∧ (rankFin G e).work≤(all G).length+1:=
  ⟨Fin.ext ((rankScan_spec e _).1.trans (rank_value G e).symm),(rankScan_spec e _).2⟩

def rawAt : raw G root k→Run (Fin (count G root k))
  | .inl (.inl e)=>let z:=rankFin G e;⟨Fin.castAdd _ (Fin.castAdd _ z.value),z.work+2⟩
  | .inl (.inr t)=>⟨Fin.castAdd _ (Fin.natAdd _ (finProdFinEquiv t)),4⟩
  | .inr i=>⟨Fin.natAdd _ i,2⟩
theorem rawAt_spec (v:raw G root k):(rawAt G root k v).value=name G root k v ∧
    (rawAt G root k v).work≤(all G).length+4:=by
  rcases v with (e|t)|i
  · obtain ⟨eq,fee⟩:=rankFin_spec G e
    simp only [rawAt,eq];exact ⟨rfl,by omega⟩
  · exact ⟨rfl,by change 4≤_;omega⟩
  · exact ⟨rfl,by change 2≤_;omega⟩

def walk {α β:Type} (f:α→Run β):List α→Run (List β)
  | []=>⟨[],1⟩
  | x::xs=>let a:=f x;let r:=walk f xs;⟨a.value::r.value,a.work+r.work+1⟩
theorem walk_value {α β:Type} (f:α→Run β) (xs:List α):
    (walk f xs).value=xs.map (fun x=>(f x).value):=by induction xs <;> simp_all [walk]
theorem walk_work {α β:Type} (f:α→Run β) (xs:List α) (c:ℕ) (bound:∀x∈xs,(f x).work≤c):
    (walk f xs).work≤xs.length*(c+1)+1:=by
  induction xs with
  | nil=>simp [walk]
  | cons x xs ih=>
    have a:=bound x (by simp)
    have b:=ih (fun z hz=>bound z (by simp [hz]))
    change (f x).work+(walk f xs).work+1≤(xs.length+1)*(c+1)+1
    rw [Nat.add_mul,Nat.one_mul];omega

def lit (x:raw G root k×Bool):Run (Fin (count G root k)×Bool):=
  let a:=rawAt G root k x.1;⟨(a.value,x.2),a.work+1⟩
def indexed:=walk (walk (lit G root k)) (base G root k)
theorem indexed_value:(indexed G root k).value=numeric G root k:=by
  simp only [indexed,walk_value,lit,(rawAt_spec ..).1,numeric,rename]
theorem indexed_work:(indexed G root k).work≤(base G root k).length*(3*((all G).length+6)+2)+1:=by
  apply walk_work
  intro c hc
  have w: c.length≤3:=(TruthCNF.output_size (circuit G root k).body (circuit G root k).output).2 c hc
  have h:=walk_work (lit G root k) c ((all G).length+5) (fun x _=>Nat.add_le_add_right (rawAt_spec G root k x.1).2 1)
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ w) 1)

theorem clone_work:
    let S:=1000*(N+1)^2*(k+1)
    (emit (numeric G root k)).value=clauses G root k ∧ (emit (numeric G root k)).work≤32*(4*S+5)^3:=by
  obtain ⟨v,q⟩:=measures G root k
  have n0:(numeric G root k).length≤(clauses G root k).length:=by
    change _≤(PermissionOrderedCloneFormula.formula _).length;rw [PermissionOrderedCloneFormula.count_rows];omega
  have b:B (numeric G root k)≤4*(1000*(N+1)^2*(k+1))+5:=by unfold B;unfold names at v;omega
  exact ⟨emit_value _,(emit_cost _ (numeric_width G root k)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 3))⟩

end Paper7.GraphExactThree.Graph
#print axioms Paper7.GraphExactThree.Graph.indexed_work
#print axioms Paper7.GraphExactThree.Graph.clone_work
