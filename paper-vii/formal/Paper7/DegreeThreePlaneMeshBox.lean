import Paper7.DegreeThreePlaneMeshShift

/-! Integer rectangular panels compose across complete horizontal or
vertical seams. The bounds record transversality for the next join. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh
namespace Layout
variable {I J:Type} {A:Layout I} {B:Layout J} {q r:Axis} {k a b:ℤ} (u:Below A q k) (v:Above B q k)
theorem join_below (x:Below A r a) (y:Below B r a):Below (join A B q k u v) r a where
  bound:=by rintro p (h|h);exact x.bound p h;exact y.bound p h
  strict:=by rintro (e|e);exact x.strict e;exact y.strict e
theorem join_above (x:Above A r a) (y:Above B r a):Above (join A B q k u v) r a where
  bound:=by rintro p (h|h);exact x.bound p h;exact y.bound p h
  strict:=by rintro (e|e);exact x.strict e;exact y.strict e
theorem Below.relax (x:Below A r a) (h:a≤b):Below A r b where
  bound:=fun p m=>(x.bound p m).trans h
  strict:=fun e=>(x.strict e).imp (fun t=>t.trans_le h) (fun t=>t.trans_le h)
theorem Above.relax (x:Above A r a) (h:b≤a):Above A r b where
  bound:=fun p m=>h.trans (x.bound p m)
  strict:=fun e=>(x.strict e).imp (fun t=>h.trans_lt t) (fun t=>h.trans_lt t)
end Layout

structure Box (w h:ℕ) where
  Id:Type
  mesh:Layout Id
  left_:Layout.Above mesh .x 0
  right_:Layout.Below mesh .x w
  bottom:Layout.Above mesh .y 0
  top:Layout.Below mesh .y h

namespace Box
variable {w h z:ℕ}
def side (A:Box w h) (B:Box z h):Box (w+z) h:=by
  let t:Point:=(w,0)
  let D:=B.mesh.shift t
  have l:Layout.Above D .x w:=by simpa only [t,coord,add_zero] using Layout.shift_above B.left_ t
  have r:Layout.Below D .x ((w+z:ℕ):ℤ):=by simpa only [t,coord,Nat.cast_add] using Layout.shift_below B.right_ t
  have b:Layout.Above D .y 0:=by simpa only [t,coord,add_zero] using Layout.shift_above B.bottom t
  have a:Layout.Below D .y h:=by simpa only [t,coord,zero_add] using Layout.shift_below B.top t
  refine ⟨A.Id⊕B.Id,A.mesh.join D .x w A.right_ l,?_,?_,?_,?_⟩
  · exact Layout.join_above _ _ A.left_ (l.relax (by omega))
  · exact Layout.join_below _ _ (A.right_.relax (by omega)) r
  · exact Layout.join_above _ _ A.bottom b
  · exact Layout.join_below _ _ A.top a

def stack (A:Box w h) (B:Box w z):Box w (h+z):=by
  let t:Point:=(0,h)
  let D:=B.mesh.shift t
  have b:Layout.Above D .y h:=by simpa only [t,coord,add_zero] using Layout.shift_above B.bottom t
  have a:Layout.Below D .y ((h+z:ℕ):ℤ):=by simpa only [t,coord,Nat.cast_add] using Layout.shift_below B.top t
  have l:Layout.Above D .x 0:=by simpa only [t,coord,add_zero] using Layout.shift_above B.left_ t
  have r:Layout.Below D .x w:=by simpa only [t,coord,zero_add] using Layout.shift_below B.right_ t
  refine ⟨A.Id⊕B.Id,A.mesh.join D .y h A.top b,?_,?_,?_,?_⟩
  · exact Layout.join_above _ _ A.left_ l
  · exact Layout.join_below _ _ A.right_ r
  · exact Layout.join_above _ _ A.bottom (b.relax (by omega))
  · exact Layout.join_below _ _ (A.top.relax (by omega)) a

def empty (w h:ℕ):Box w h:=by
  let D:Layout Empty:={vertex:=fun _=>False,s:=Empty.elim,d:=Empty.elim,endpoints:=fun e=>e.elim,clear:=fun e=>e.elim,separate:=fun e=>e.elim}
  exact ⟨Empty,D,⟨fun _ h=>False.elim h,fun e=>e.elim⟩,⟨fun _ h=>False.elim h,fun e=>e.elim⟩,
    ⟨fun _ h=>False.elim h,fun e=>e.elim⟩,⟨fun _ h=>False.elim h,fun e=>e.elim⟩⟩
end Box
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Box.side
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Mesh.Box.stack
