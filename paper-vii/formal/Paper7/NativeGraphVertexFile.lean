import Paper7.NativeGraphVertexProgram
import Paper7.NativePhysicalStreamFile
import Paper7.CircuitLanguageCountReduction

/-! One fixed ordinary machine, starting at the standard compact
endpoint source, prints every graph-determined vertex word in order.
It counts and resolves trials on real input and homes the output. -/
namespace Paper7.NativeGraphProgram
open NativeGraphLabels NativeGraphTrial NativeGraphMeasure NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree NativeGraphCounter
open PermissionBareRecordRelation PermissionBarePhysicalField CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def present (q:Fin 6→Term k) (t word:Term k):Rel k:=.and (.pure_ (less word (q 3))) (.read (vertexT (q 5) (stride q) (offset q) t word))
def fieldWidth:Term 7:=(Term.constant 6).times (.var 3)
def nodeWord:Plan 8:=select_ (present (up (up dims)) index.up index) (word u.up.up u.up.up fieldWidth.up.up index)
def output:Plan 7:=times ((Term.var 1).plus (.var 2)) nodeWord
noncomputable def labelsFile (a:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B):List Bool:=
  (List.range (V+B)).flatMap (fun i=>CircuitEncoding.Code.field (6*a) (history x y a i))

theorem physical_labels (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool) (valid:W a≤E+1):
    let v:=widths E V B a;let m:=rows 0 (memory (rawEdges x y Y X)) (program.rows v)
    text_ (u.eval v) m (final_.eval v) output v=labelsFile a x y:=by
  let v:=widths E V B a;let U:=u.eval v;let cap:=final_.eval v;let C:=W a;let N:=tests E a
  let m:=rows 0 (memory (rawEdges x y Y X)) (program.rows v)
  obtain ⟨pw,_,_,hist⟩:=complete (a:=a) x y Y X
  have lim:U=sum_ E V B a:=budget_ ..
  have cw:C<U:=by change W a<_ ;rw [lim];unfold sum_;omega
  have total:V+B≤U:=by rw [lim];unfold sum_;omega
  have number_:((Term.var (k:=7) 1).plus (.var 2)).eval v=V+B:=rfl
  have power:C=2^(6*a):=(pow_mul 2 6 a).symm
  have width_:fieldWidth.eval v=6*a:=by rw [fieldWidth,Term.times_value];rfl
  change text_ U m cap output v=labelsFile a x y
  rw [output,repeat_ _ _ _ _ _ _ (number_ ▸ total),number_,labelsFile]
  apply List.flatMap_congr;intro j hj;have vertex_:=List.mem_range.mp hj
  let z:=extend v j;let value:=history x y a j
  have valueFit:value<C:=history_fits x y j
  have choice (c:ℕ) (_:c<U):(present (up (up dims)) index.up index).holds (extend z c) m cap↔c=value:=by
    let e:=extend z c
    have metric:=sizes (up (up dims)) e
    have loc:(vertexT ((up (up dims)) 5) (stride (up (up dims))) (offset (up (up dims))) index.up index).eval e=
        vertex (root.eval v) (str N C) (off N C) j c:=by
      rw [located,metric.2,metric.1];simp only [up,e,z,index_value,Term.lifted];rfl
    simp only [present,Rel.holds,less_,index_value]
    change (c<C ∧ (vertexT ((up (up dims)) 5) (stride (up (up dims))) (offset (up (up dims))) index.up index).eval e<cap ∧
      m ((vertexT ((up (up dims)) 5) (stride (up (up dims))) (offset (up (up dims))) index.up index).eval e)=true)↔_
    rw [loc]
    by_cases below:c<C
    · obtain ⟨safe,bit⟩:=hist j vertex_ c below
      change m (vertex (root.eval v) (str N C) (off N C) j c)=decide (value=c) at bit
      rw [and_iff_right below,and_iff_right safe,bit,decide_eq_true_eq];exact eq_comm
    · exact iff_of_false (fun bad=>below bad.1) (fun same=>below (same ▸ valueFit))
  let body:Plan 9:=word u.up.up u.up.up fieldWidth.up.up index
  have next_:=selected_ (present (up (up dims)) index.up index) body U m cap value z (valueFit.trans cw) choice
  change text_ U m cap (select_ _ body) z=CircuitEncoding.Code.field (6*a) value
  apply next_.trans
  let e:=extend z value
  have copied:=word_ u.up.up u.up.up fieldWidth.up.up index U e m cap
    (by simpa only [e,z,Term.lifted] using pw)
    (by simp only [e,z,Term.lifted,width_];exact (Nat.lt_two_pow_self (n:=6*a)).le.trans (power ▸ cw.le))
    (by simp only [e,z,Term.lifted,width_];exact (Nat.lt_two_pow_self (n:=6*a)).le.trans (power ▸ cw.le))
    (by rw [index_value,Term.lifted,Term.lifted];exact valueFit.le.trans cw.le)
    (by rw [index_value,Term.lifted,Term.lifted,width_,←power];exact valueFit)
  simpa only [e,z,Term.lifted,width_,index_value] using copied

theorem composed {D Q:Decider} {out:Fin D.k} {o:Fin Q.k} {f g:Input→Input} {a b c d:ℕ}
    (first_:PrintsWithin D out f (fun n=>a*(n+1)^b)) (last_:PrintsWithin Q o g (fun n=>c*(n+1)^d)):
    ∃A e,PrintsWithin (call D out Q) (slot out o) (g∘f) (fun n=>A*(n+1)^e):=by
  let P:=fun n=>a*(n+1)^b;let R:=fun n=>c*(n+P n+1)^d
  have fit (x:Input):(f x).1≤x.1+P x.1:=Decoder.size (first_ x)
  have actual:=compose first_ last_ (W:=R) (fun x=>Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (fit x) 1) d))
  have fee:PolyBound (fun n=>P n+1+R n):=by
    unfold P R
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,e,bound⟩:=fee;exact ⟨A,e,fun x=>by obtain ⟨t,ht,h⟩:=actual x;exact ⟨t,ht.trans (bound _),h⟩⟩

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun l=>A*(l+1)^e) ∧
    ∀E V B a (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool),W a≤E+1 →
      Fields.bits (f (RawFamily.binarySource (by decide:4≤252) (values E V B a) (rawEdges x y Y X)))=labelsFile a x y:=by
  obtain ⟨D,o,f,A,e,first_,prep⟩:=NativeGraphMeasure.output
  obtain ⟨Q,q,g,C,d,last_,actual⟩:=NativePhysicalSlots.Stream.physical (by decide:7≤252) program output u final_
  obtain ⟨H,b,price⟩:=composed first_ last_
  refine ⟨call D o Q,Preparation.slot o q,g∘f,H,b,price,?_⟩;intro E V B a x y Y X legal
  simp only [Function.comp_apply,prep _ _ _ _ x y Y X legal]
  have pos:0<u.eval (widths E V B a):=by rw [show u.eval (widths E V B a)=sum_ E V B a from budget_ ..];unfold sum_;omega
  exact (actual _ _ pos).trans (physical_labels x y Y X legal)

end Paper7.NativeGraphProgram
#print axioms Paper7.NativeGraphProgram.ordinary
