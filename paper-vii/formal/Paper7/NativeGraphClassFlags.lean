import Paper7.NativeGraphVertices
import Paper7.NativeGraphChosenLayout

/-! Determine an edge's ordered label class from its original two
incidences and the two actually computed winning words. Empty vertex
lists and repeated physical edges require no special case. -/
namespace Paper7.NativeGraphTrial
open NativeGraphLabels NativePhysicalSlots.Packing NativeGraphCounter
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
attribute [local instance] Classical.propDecidable

def ownerWord (r:Bool) (q:Dims k) (e value:Term k):Rel k:=
  let n:=if r then q 2 else q 1
  .ex n (.and (sees r (q 4).up (q 1).up (q 2).up e.up index)
     (.read (vertexT (q 5).up (stride q).up (offset q).up (keyT r (q 1).up index) value.up)))

theorem owns (r:Bool) (q:Dims k) (e word:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B)
    (dims_:(q 0).eval v=E ∧ (q 1).eval v=V ∧ (q 2).eval v=B ∧ (q 3).eval v=W a)
    (p:pins m C ((q 4).eval v) V B E (ids x) (ids y))
    (s:Past m C ((q 5).eval v) (str (tests E a) (W a)) (off (tests E a) (W a)) (W a) (V+B) (history x y a))
    (i:Fin E) (edge:e.eval v=i.val) (small:word.eval v<W a):
    (ownerWord r q e word).holds v m C↔history x y a (keyNat r V ((if r then ids y else ids x) i.val))=word.eval v:=by
  obtain ⟨ed,vl,vr,ws⟩:=dims_
  let lim:=if r then B else V;let n:=if r then q 2 else q 1;let id:=(if r then ids y else ids x) i.val
  have at_:n.eval v=lim:=by cases r <;>assumption
  have valid:id<lim:=by cases r <;>simp only [id,lim,Bool.false_eq_true,if_false,if_true,original_id];exact (x i).isLt;exact (y i).isLt
  have num:=sizes q v;rw [ed,ws] at num
  have fit (j:ℕ) (h:j<lim):keyNat r V j<V+B:=key_fits r j h
  have one (j:ℕ) (h:j<lim):
      (sees r (q 4).up (q 1).up (q 2).up e.up index).holds (extend v j) m C ∧
      (Rel.read (vertexT (q 5).up (stride q).up (offset q).up (keyT r (q 1).up index) word.up)).holds (extend v j) m C ↔
        j=id ∧ history x y a (keyNat r V j)=word.eval v:=by
    have seen:=sees_ r (q 4).up (q 1).up (q 2).up e.up index (extend v j) m C E (ids x) (ids y)
    simp only [Term.lifted,index_value,vl,vr,edge] at seen
    rw [seen p i.isLt h]
    apply and_congr_right;intro _
    change (_<C∧m _=true)↔_
    rw [located,Term.lifted,Term.lifted,Term.lifted,at_key,Term.lifted,index_value,vl,Term.lifted,num.1,num.2]
    rw [show entries E (W a)=tests E a from rfl]
    obtain ⟨room,bit⟩:=s _ (fit j h) _ small
    rw [and_iff_right room,bit,decide_eq_true_eq]
  change (∃j<n.eval v,_)↔_;rw [at_];constructor
  · rintro ⟨j,hj,data⟩;obtain ⟨rfl,eq⟩:=(one j hj).mp data;exact eq
  · intro eq;exact ⟨id,valid,(one _ valid).mpr ⟨rfl,eq⟩⟩

def namedClass (q:Dims k) (e classId:Term k):Rel k:=
  .ex (q 3) (.ex (q 3).up (.and (.pure_ (.eq classId.up.up (index.plus ((q 3).up.up.times index.up))))
    (.and (ownerWord false (up (up q)) e.up.up index.up) (ownerWord true (up (up q)) e.up.up index))))

theorem class_number (x:Fin E→Fin V) (y:Fin E→Fin B) (i:Fin E):
    (number a (graphTag x y a i)).val=history x y a (V+(y i).val)+W a*history x y a (x i).val:=by
  change (finFunctionFinEquiv (finalWord x y (.inr (y i)))).val+W a*(finFunctionFinEquiv (finalWord x y (.inl (x i)))).val=_
  rw [finalWord,finalWord,numeric_code _ (Fin.isLt _),numeric_code _ (Fin.isLt _),key_left,key_right];rfl

theorem class_ (q:Dims k) (e cls:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B)
    (dims_:(q 0).eval v=E ∧ (q 1).eval v=V ∧ (q 2).eval v=B ∧ (q 3).eval v=W a)
    (p:pins m C ((q 4).eval v) V B E (ids x) (ids y))
    (s:Past m C ((q 5).eval v) (str (tests E a) (W a)) (off (tests E a) (W a)) (W a) (V+B) (history x y a))
    (i:Fin E) (edge:e.eval v=i.val):
    (namedClass q e cls).holds v m C↔cls.eval v=(number a (graphTag x y a i)).val:=by
  let K:=W a;let l:=history x y a (x i).val;let r:=history x y a (V+(y i).val)
  have ws: (q 3).eval v=K:=dims_.2.2.2
  have exact_ (j h:ℕ) (jl:j<K) (hr:h<K):let w:=extend (extend v j) h
      (cls.up.up.eval w=(index.plus ((q 3).up.up.times index.up)).eval w) ∧
      (ownerWord false (up (up q)) e.up.up index.up).holds w m C ∧ (ownerWord true (up (up q)) e.up.up index).holds w m C ↔
        cls.eval v=h+K*j ∧ l=j ∧ r=h:=by
    let v':=extend (extend v j) h
    have A:=owns false (up (up q)) e.up.up index.up v' m C x y (a:=a)
    have Z:=owns true (up (up q)) e.up.up index v' m C x y (a:=a)
    simp only [up,v',Term.lifted,index_value,Bool.false_eq_true,if_false,if_true,keyNat,original_id] at A Z
    simp only [Term.lifted,index_value,Term.plus,Term.eval,Bin.eval,Term.times_value,ws,
      A dims_ p s i edge jl,Z dims_ p s i edge hr,l,r,K]
  change (∃j<(q 3).eval v,∃h<(q 3).up.eval (extend v j),_)↔_
  simp only [Term.lifted,ws,class_number];constructor
  · rintro ⟨j,jl,h,hr,data⟩;obtain ⟨eq,el,er⟩:=(exact_ j h jl hr).mp data;change cls.eval v=r+K*l;rw [el,er];exact eq
  · intro eq;exact ⟨l,history_fits x y _,r,history_fits x y _,(exact_ _ _ (history_fits x y _) (history_fits x y _)).mpr ⟨eq,rfl,rfl⟩⟩

end Paper7.NativeGraphTrial
#print axioms Paper7.NativeGraphTrial.class_
