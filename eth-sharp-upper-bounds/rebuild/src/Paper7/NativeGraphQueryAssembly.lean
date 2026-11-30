import Paper7.NativeGraphQueryWindows

/-! The final ordinary printer recovers the actual count and width
from the isolated graph computation, then emits the exact original
thirteen fields and all ring, geometry, symbol and exponent bytes. -/
namespace Paper7.NativeGraphQuery
open NativeGraphEmbed NativeGraphTable NativeGraphLabels NativeGraphProgram NativeGraphMeasure NativeGraphTrial NativeGraphWriter NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeGraphFrame NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree PermissionBareRecordRelation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem assembled_file (v:Fin 14→ℕ) (x:Fin (v 0)→Fin (v 1)) (y:Fin (v 0)→Fin (v 2)) (Y X:Fin (v 0)→Bool)
    (pay tail_:List Bool) (plen:pay.length=algebraSize v) (alen:tail_.length=exponentSize v (packets (graphTag x y (v 3))))
    (axis:v 7<v 3) (words_:W (v 3)≤v 0+1) (density:packets (graphTag x y (v 3))≤3*v 0):
    let a:=v 3;let P:=packets (graphTag x y a);let z:=observed v;let xs:=originalBits (rawEdges x y Y X) pay tail_
    let m:=rows 0 (memory (pre v xs)) (compute.rows z)
    text_ (base.eval z) m (cap.eval z) script z=
      Fields.bits (RawFamily.binarySource (by decide:13≤252) (counts v P) (pay++(bytes_ x y a Y X++tail_))):=by
  let a:=v 3;let P:=packets (graphTag x y a);let h:=widths (v 0) (v 1) (v 2) a;let z:=observed v;let t:=extend (extend z P) P.size
  let R:=rawEdges x y Y X;let xs:=originalBits R pay tail_
  let m:=rows 0 (memory (pre v xs)) (compute.rows z);let s:=rows 0 (memory R) (whole.rows h)
  let N:=size_ v;let L:=u.eval h;let C:=end_.eval h;let H:=cap.eval z
  have eqN:base.eval z=N:=measured_size v
  have eqL:localU.eval z=L:=(Family.Window.term_value ..).trans (congrArg (fun t=>u.eval t) (names v))
  have eqC:localCap.eval z=C:=(Family.Window.term_value ..).trans (congrArg (fun t=>end_.eval t) (names v))
  have eqH:H=base.eval z+C:=congrArg (base.eval z+·) eqC
  have eR:rawLen.eval z=R.length:=(raw_len v).trans (raw_size x y Y X).symm
  obtain ⟨fit_,space_,full_⟩:=bounds_ v x y Y X axis words_ density
  have eqS:L=sum_ (v 0) (v 1) (v 2) a:=budget_ ..
  have small:P<L:=eqS ▸ fit_;have room:L≤N:=eqS ▸ space_
  have real:R.length+pay.length+tail_.length≤N:=by rw [plen,alen];exact full_
  have raw:view (memory xs) 0 R.length=R:=(view_split (memory xs) 0 R (pay++tail_) (memory_view xs)).1
  obtain ⟨old,mapped⟩:=run_graph v xs x y Y X raw
  change ∀j:ℕ,j<N→m j=memory xs j at old
  change ∀j:ℕ,j<C→m (N+j:ℕ)=s j at mapped
  have runtime:∀j:ℕ,j<C→m (base.eval z+j:ℕ)=s j:=by rw [eqN];exact mapped
  obtain ⟨ready,grid,_⟩:=prepared (a:=a) x y Y X
  change Ready source h s C a x y at ready;change Powers s L L C at grid
  have choose:=choose_count args7 base assembled z m s C H N x y (names v) ready grid eqH runtime small room
  have pp_:P≤N:=small.le.trans room
  let qa:=Family.Window.raise (Family.Window.raise args7)
  have args_:Family.Window.args qa t=extend (extend h P) P.size:=by
    simp only [qa,t,Family.Window.raise_value,show Family.Window.args args7 z=h from names v]
  have moved:=printed chunk qa base.up.up localU.up.up t m s C H N
  simp only [t,Term.lifted,eqL] at moved
  have piece:text_ N m H embedded t=bytes_ x y a Y X:=by
    apply (moved eqH runtime room).trans;rw [args_];exact original_chunk x y Y X words_ density
  obtain ⟨_,payWindow,tailWindow⟩:=windows m R pay tail_ N real old
  have bytesN:N≤H:=by rw [eqH,eqN];omega
  have l:=two_lengths v P
  have pm:wordsLen.eval t=pay.length:=l.1.trans plen.symm
  have ad:modesLen.eval t=tail_.length:=l.2.trans alen.symm
  have at_:rawLen.up.up.eval t=R.length:=by rw [Term.lifted,Term.lifted];exact eR
  have atEnd:(rawLen.up.up.plus wordsLen).eval t=R.length+pay.length:=by change _+_=_;rw [at_,pm]
  have payload_:text_ N m H (interval rawLen.up.up wordsLen) t=pay:=by
    rw [interval_ _ _ _ _ _ _ (pm ▸ by omega) (by rw [at_,pm];omega),at_,pm];exact payWindow
  have end_:text_ N m H (interval (rawLen.up.up.plus wordsLen) modesLen) t=tail_:=by
    rw [interval_ _ _ _ _ _ _ (ad ▸ by omega) (by rw [atEnd,ad];omega),atEnd,ad];exact tailWindow
  have all_:Family.Window.args (thirteen f21 index.up) t=counts v P:=dims13 v P
  have batched:=framed (by decide:13≤252) (thirteen f21 index.up) content t m H N (fun j=>
    (congrFun all_ j).le.trans (all_counts v P pp_ j))
  change text_ (base.eval z) m H script z=_;rw [eqN];apply choose.trans;apply batched.trans
  change Fields.bits (RawFamily.binarySource (by decide:13≤252) (Family.Window.args (thirteen f21 index.up) t) (_++(_++_)))=_
  rw [all_,payload_,piece,end_]

end Paper7.NativeGraphQuery
#print axioms Paper7.NativeGraphQuery.assembled_file
