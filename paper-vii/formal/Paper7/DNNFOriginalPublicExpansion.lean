import Paper7.DNNFOriginalPublicWidth

/-! Read the postorder bit file and the unary width, and physically write
the normalized arity file including all padded unary nodes. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Width
open OrdinarySource BitRows WordSimulation WordSimulation.MultiTape

def stepCount (w : ℕ) (b : Bool) := if b then 2*w+3 else 1

theorem letter (f : ℤ→Option Bool) (w : ℕ) (p : ℤ) (ys : List Arity) (b : Bool) (h : f p=some b) :
    Streaming.Runs schema f (unary w) ⟨.scan,p,0,ys⟩ (stepCount w b) ⟨.scan,p+1,0,ys++fragment w b⟩ := by
  cases b with
  | false=>simpa [stepCount,fragment,Streaming.next,schema,rule,h,displacement] using Streaming.single schema f (unary w) ⟨.scan,p,0,ys⟩
  | true=>
    have first : Streaming.Runs schema f (unary w) ⟨.scan,p,0,ys⟩ 1 ⟨.forward true,p+1,1,ys⟩:=by
      simpa [Streaming.next,schema,rule,h,displacement] using Streaming.single schema f (unary w) ⟨.scan,p,0,ys⟩
    have time : 1+(2*w+2)=stepCount w true:=by simp [stepCount];omega
    simpa only [time,forwardEnd,if_true,unitOut,fragment] using first.chain schema (loop f w true (p+1) ys)

def Loaded (f : ℤ→Option Bool) (p : ℤ) (xs : List Bool) := ∀j : Fin xs.length,f (p+j.val)=some (xs.get j)

theorem consume (f : ℤ→Option Bool) (w : ℕ) (p : ℤ) (ys : List Arity) (xs : List Bool) (h : Loaded f p xs) :
    Streaming.Runs schema f (unary w) ⟨.scan,p,0,ys⟩ (xs.map (stepCount w)).sum
      ⟨.scan,p+xs.length,0,ys++xs.flatMap (fragment w)⟩ := by
  induction xs generalizing p ys with
  | nil=>simp [Streaming.Runs,MultiTape.run]
  | cons a xs ih=>
    have current : f p=some a:=by simpa using h ⟨0,by simp⟩
    have tail : Loaded f (p+1) xs := by
      intro j
      have eq : p+1+j.val=p+(j.succ.val:ℤ):=by change p+1+(j.val:ℤ)=p+((j.val+1:ℕ):ℤ);push_cast;omega
      rw [eq];exact h j.succ
    have before:=letter f w p ys a current
    have after:=ih (p+1) (ys++fragment w a) tail
    have pos : p+1+xs.length=p+(a::xs).length:=by simp;omega
    simpa only [pos,List.map_cons,List.sum_cons,List.flatMap_cons,List.append_assoc] using before.chain schema after

theorem final_pass (f : ℤ→Option Bool) (w : ℕ) (xs : List Bool) (h : Loaded f 0 xs) (end_ : f xs.length=none) :
    Streaming.Runs schema f (unary w) ⟨.scan,0,0,[]⟩ ((xs.map (stepCount w)).sum+(2*w+3))
      ⟨.done,xs.length,0,normalize w xs⟩ := by
  let ys:=xs.flatMap (fragment w)
  have early : Streaming.Runs schema f (unary w) ⟨.scan,0,0,[]⟩ (xs.map (stepCount w)).sum ⟨.scan,xs.length,0,ys⟩:=by
    simpa [ys] using consume f w 0 [] xs h
  have enter : Streaming.Runs schema f (unary w) ⟨.scan,xs.length,0,ys⟩ 1 ⟨.forward false,xs.length,1,ys⟩:=by
    simpa [Streaming.next,schema,rule,end_,displacement] using Streaming.single schema f (unary w) ⟨.scan,xs.length,0,ys⟩
  have duration : 1+(2*w+2)=2*w+3:=by omega
  simpa only [duration,forwardEnd,Bool.false_eq_true,if_false,unitOut,List.append_nil,normalize,ys] using
    early.chain schema (enter.chain schema (loop f w false xs.length ys))

def tape (xs : List Bool) (z : ℤ) : Option Bool := if z<0 then none else xs[z.toNat]?

theorem bound (w : ℕ) (xs : List Bool) : (xs.map (stepCount w)).sum+(2*w+3)≤(xs.length+1)*(2*w+3) := by
  have goes : (xs.map (stepCount w)).sum≤xs.length*(2*w+3) := by
    induction xs with
    | nil=>simp
    | cons b xs ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul xs.length]
      cases b <;> simp [stepCount] <;> omega
  rw [Nat.succ_mul xs.length];omega

theorem arities (s : Shape V) (data : Site s→SiteData I a w) :
    let xs:=postorder s
    let expected:=encoded (originalPlan s data).layout
    let steps:=(xs.map (stepCount w)).sum+(2*w+3)
    let actual:=run (Streaming.machine schema) (Streaming.config schema (tape xs) (unary w) ⟨.scan,0,0,[]⟩) steps
    actual.head 2=expected.length ∧ (∀j : Fin expected.length,∀k,actual.tape 2 j.val k=arity (expected.get j) k) ∧
      steps≤(xs.length+1)*(2*w+3) := by
  let xs:=postorder s
  have h : Loaded (tape xs) 0 xs:=by intro j;simp [tape]
  have eof : tape xs xs.length=none:=by simp [tape]
  have run_:=final_pass (tape xs) w xs h eof
  change run _ _ _=_ at run_
  rw [←normalized_geometry s data] at run_
  dsimp only
  rw [run_]
  refine ⟨rfl,?_,bound w xs⟩
  intro j k
  change arity (Streaming.sym .atom (encoded (originalPlan s data).layout) (j.val:ℤ)) k=_
  have eq : Streaming.sym .atom (encoded (originalPlan s data).layout) (j.val:ℤ)=(encoded (originalPlan s data).layout).get j:=by
    simp [Streaming.sym]
  rw [eq]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Width
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Width.arities
