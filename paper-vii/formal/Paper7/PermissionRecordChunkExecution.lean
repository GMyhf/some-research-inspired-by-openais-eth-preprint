import Paper7.PermissionRecordChunks

/-! A layout derivation for the numerical fields is replayed by the
actual row interpreter. Later fields see the original input bytes. -/
namespace Paper7.PermissionRecordChunks
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree NativeBinary
open PermissionExposedWriting PermissionExposedWriteLoop CircuitEncoding.Code
theorem sound {raw N} {p:Chunk k} {v xs} (h:Spells raw N p v xs) (m:ℤ→Bool)
    (prefix_:agree N m raw) (a cap:Term k) (start:N≤a.eval v) (room:a.eval v+xs.length≤cap.eval v):
    Writes (cap.eval v) (a.eval v) xs m (rows 0 m ((render p a cap).rows v)):=by
  induction h generalizing m with
  | fill n b v=>exact repeated n a b v m _
  | bit j f v hi=>
    have wr:=PermissionExposedWriting.bit j a f v m (cap.eval v)
    rw [prefix_ _ hi] at wr;exact wr
  | field w x v fits=>exact field_ w x a cap v m (by rwa [field_length] at room) fits
  | @seq k p q v x y left right l r=>
    let old:=rows 0 m ((render p a cap).rows v)
    have lroom:a.eval v+x.length≤cap.eval v:=by rw [List.length_append] at room;omega
    have part:=l m prefix_ a cap start lroom
    have same:agree N old raw:=fun j hj=>(part.2 j (by omega) (.inl (by omega))).trans (prefix_ j hj)
    let dst:=a.plus (width_ p)
    have av:dst.eval v=a.eval v+x.length:=by change a.eval v+(width_ p).eval v=_;rw [←length_ left]
    have last:=r old same dst cap (by rw [av];omega) (by rw [av];rw [List.length_append] at room;omega)
    rw [av] at last
    change Writes _ _ _ m (rows 0 m (((render p a cap).rows v)++((render q dst cap).rows v)))
    rw [rows_append];exact PermissionExposedWriting.append _ _ _ _ m old _ lroom part last
  | each n b p v f h size ih=>
    apply PermissionExposedWriteLoop.printed n (render p (position a b) cap.up) v m N (a.eval v) (cap.eval v) f start room
    intro j hj old saved
    let V:=extend v j
    have addr:(position a b).eval V=a.eval v+j*b.eval v:=by simp only [position,V,Term.plus,Term.eval,Bin.eval,Term.times_value,Term.lifted,index_value]
    have pre:(tape f j).length=j*b.eval v:=PermissionExposedRecordScan.tlen f j _ (fun i hi=>size i (by omega))
    have next_:a.eval v+(tape f (j+1)).length≤cap.eval v:=(Nat.add_le_add_left (mono f hj) _).trans room
    rw [extend_,List.length_append,pre] at next_
    have actual:=ih j hj old (fun i hi=>(saved i hi).trans (prefix_ i hi)) (position a b) cap.up
      (by rw [addr];omega) (by rw [addr,Term.lifted];omega)
    change (position a b).eval (extend v j)=a.eval v+j*b.eval v at addr
    rw [pre];simpa only [addr,Term.lifted] using actual
  | pick s n f b p v x space width small bytes body len ih=>
    have before:view m (f.eval v) (s.eval v+1)=view raw (f.eval v) (s.eval v+1):=by
      apply view_congr;intro i hi;exact prefix_ _ (by omega)
    have real_:=before.trans (bytes.trans (PermissionExposedParameterField.field_reverse _ _ (small.trans_le width)))
    let F:=render p a.up cap.up
    have eq:=NativeFieldChoice.value F s n f cap v x m width small real_
    have high:=NativeFieldChoice.live_bound F n cap v
    have comp:=ih m prefix_ a.up cap.up (by rwa [Term.lifted]) (by rwa [Term.lifted,Term.lifted])
    simp only [Term.lifted] at comp
    apply PermissionExposedPhysicalLiteral.transport (cap.eval v) (a.eval v) _ m _ _ (by omega) _ comp
    intro j hj;exact eq j (by omega)

#print axioms sound
end Paper7.PermissionRecordChunks
