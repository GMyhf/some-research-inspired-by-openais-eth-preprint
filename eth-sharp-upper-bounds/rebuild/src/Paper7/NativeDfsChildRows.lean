import Paper7.NativeDfsEdgeRecord

noncomputable section
namespace Paper7.NativeDfsNetwork.Scan
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphTable
open NativeGraphLabels NativeGraphTrial NativeGraphWriter NativeGraphCounter NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBarePhysicalField PermissionBareRecordRelation

variable {E V B a:ℕ} (x:Fin E→Fin V) (y:Fin E→Fin B) (D:Fin a) (G:Fin 64)
def mask (r:Bool) (i:Fin E):Bool:=if r then flag (colGroup x y D∘y) G i else flag (rowGroup x y D∘x) G i
abbrev Lefts:= {e:Fin E//rowGroup x y D (x e)=G}
abbrev Rights:= {e:Fin E//colGroup x y D (y e)=G}
def namedHalf (r:Bool) (i:Fin E) (on_:mask x y D G r i=true):Lefts x y D G⊕Rights x y D G:=by
  cases r
  · exact .inl ⟨i,by simpa only [mask,Bool.false_eq_true,if_false,flag,decide_eq_true_eq,Function.comp_apply] using on_⟩
  · exact .inr ⟨i,by simpa only [mask,if_true,flag,decide_eq_true_eq,Function.comp_apply] using on_⟩

theorem old_name (r:Bool) (i:Fin E) (on_:mask x y D G r i=true):
    oldIndex r x y D G i=
      (oldNumber (rowGroup x y D) (colGroup x y D) G
        (halfOwner x y (rowGroup x y D) (colGroup x y D) G (namedHalf x y D G r i on_))).val:=by
  have eq:=rank_old (rowGroup x y D) (colGroup x y D) G
    (halfOwner x y (rowGroup x y D) (colGroup x y D) G (namedHalf x y D G r i on_))
  cases r <;>exact eq

def part (r:Bool) (P:Ports k) (b u d g top vw pw:Term k):Plan k:=
  maskedLoop (P.dims 0) (Scan.sideTest r P.up b.up u.up d.up g.up index)
    (record r P.up b.up u.up top.up vw.up pw.up index)

def sideBytes (r:Bool) (i:Fin E):List Bool:=
  CircuitEncoding.Code.field (childV (rowGroup x y D) (colGroup x y D) G).size (oldIndex r x y D G i)++
    (CircuitEncoding.Code.field (packets (graphTag x y a)).size (placement (graphTag x y a) i).1.val++[false,false])

theorem part_code (r:Bool) (P:Ports k) (b u d g top vw pw:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ)
    (state:Counted P b u top v m C x y D G) (lim:u.eval v=U) (we:W a≤U) (er:E≤U) (vfit:V+B<U)
    (pfit:packets (graphTag x y a)<U) (di:d.eval v=D.val) (gi:g.eval v=G.val)
    (vw_:vw.eval v=(childV (rowGroup x y D) (colGroup x y D) G).size) (pw_:pw.eval v=(packets (graphTag x y a)).size):
    text_ U m C (part r P b u d g top vw pw) v=(slots (mask x y D G r)).flatMap (sideBytes x y D G r):=by
  refine masked_ _ _ _ _ _ _ _ state.ready.sizes_.1 er _ _ ?_ ?_
  · intro i;let z:=extend v i.val
    have h:=edge_group r P.up index b.up u.up d.up z m C x y (state.ready.lifted i.val) i (index_value ..) D
    simp only [z,Term.lifted] at h
    have good:=at_value _ g.up z m C _ (h di state.powers (lim ▸ we))
    simp only [z,Term.lifted,gi] at good
    apply good.trans
    cases r <;>simp only [mask,flag,Bool.false_eq_true,if_false,if_true,decide_eq_true_eq,Function.comp_apply] <;>
      exact ⟨fun h=>(Fin.ext h).symm,fun h=>congrArg Fin.val h.symm⟩
  · intro i on_
    have fit:=old_name x y D G r i on_
    have bounds:=record_code r P.up b.up u.up top.up vw.up pw.up index (extend v i.val) m C U x y D G (state.lifted i.val)
      i (index_value ..)
    simp only [Term.lifted] at bounds
    rw [bounds lim vfit pfit vw_ pw_ (fit ▸ (Fin.isLt _)),vw_,pw_]
    rfl

end Paper7.NativeDfsNetwork.Scan
#print axioms Paper7.NativeDfsNetwork.Scan.part_code
