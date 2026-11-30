import Paper7.AlgebraPermissionExposedWriteField
import Paper7.NativeBinaryView

/-! Print a consecutive string on an accumulating output tape. Adjacent
writes concatenate as they run, with every other byte below the scratch
frontier preserved. Both constant and source-dependent signed bits are
ordinary one-row writes. -/
namespace Paper7.PermissionExposedWriting
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat NativeBinary
open CircuitEncoding.Code

def Writes (cap a:ℕ) (xs:List Bool) (old new_:ℤ→Bool):Prop:=
  view new_ a xs.length=xs ∧ ∀i:ℕ,i ≤ cap → (i < a ∨ a+xs.length ≤ i) → new_ i=old i

theorem empty (cap a:ℕ) (m:ℤ→Bool):Writes cap a [] m m:=⟨rfl,fun _ _ _=>rfl⟩

theorem append (cap a:ℕ) (xs ys:List Bool) (m s out:ℤ→Bool)
    (room:a+xs.length≤cap) (left_:Writes cap a xs m s) (right_:Writes cap (a+xs.length) ys s out):
    Writes cap a (xs++ys) m out:=by
  obtain ⟨v,k⟩:=left_;obtain ⟨w,g⟩:=right_
  constructor
  · rw [List.length_append,view_append,w]
    apply congrArg (·++ys);apply Eq.trans _ v
    simp only [view_ofFn];apply congrArg List.ofFn;funext j
    exact g _ (by have:=j.isLt;omega) (Or.inl (Nat.add_lt_add_left j.isLt a))
  · intro i hi area;rw [List.length_append] at area
    exact (g _ hi (by omega)).trans (k _ hi (by omega))

def single (src dst:Term d) (f:Bool→Bool):Family d:=gateTemplate src src dst (fun x _=>f x)
theorem bit (src dst:Term d) (f:Bool→Bool) (v:Fin d→ℕ) (m:ℤ→Bool) (cap:ℕ):
    Writes cap (dst.eval v) [f (m (src.eval v))] m (rows 0 m ((single src dst f).rows v)):=by
  constructor
  · change [writeRow 0 m (gate (src.eval v) (src.eval v) (dst.eval v) (fun x _=>f x)) (dst.eval v)]=_
    rw [gate_value,if_pos rfl]
  · intro i _ side
    change writeRow 0 m (gate (src.eval v) (src.eval v) (dst.eval v) (fun x _=>f x)) i=m i
    simp only [List.length_cons,List.length_nil] at side
    rw [gate_value,if_neg (by omega)]

def repeat_ (len dst:Term d) (q:Bool):Family d:=
  let after:=(dst.plus len).up
  mapTemplate len after after dst (fun _ _=>q)
theorem repeated (len dst:Term d) (q:Bool) (v:Fin d→ℕ) (m:ℤ→Bool) (cap:ℕ):
    Writes cap (dst.eval v) (List.replicate (len.eval v) q) m (rows 0 m ((repeat_ len dst q).rows v)):=by
  let A:=fun i:ℕ=>((dst.plus len).up).eval (extend v i)
  have safe (i:ℕ) (_:i<len.eval v):A i<dst.eval v ∨ dst.eval v+len.eval v≤A i:=by right;rw [show A i=(dst.plus len).eval v from Term.lifted ..];rfl
  simp only [Writes,repeat_,map_template,List.length_replicate]
  constructor
  · rw [map_disjoint _ A A _ _ m safe safe];simp
  · intro i _ area;exact map_outside _ A A _ _ m i area

theorem field_ (w n dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (room:dst.eval v+w.eval v≤cap.eval v) (fits:n.eval v<2^w.eval v):
    Writes (cap.eval v) (dst.eval v) (field (w.eval v) (n.eval v)) m
      (rows 0 m ((PermissionExposedWriteField.write w n dst cap).rows v)):=by
  simpa only [Writes,field_length] using PermissionExposedWriteField.written w n dst cap v m room fits

#print axioms append
#print axioms repeated
#print axioms field_
end Paper7.PermissionExposedWriting
