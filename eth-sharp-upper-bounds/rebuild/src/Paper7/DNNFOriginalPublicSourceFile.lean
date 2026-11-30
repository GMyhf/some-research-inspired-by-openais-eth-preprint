import Paper7.DNNFOriginalPublicSourceExpand

/-! Expansion of the complete bare-geometry stream, with an explicit
terminal glyph. Its cost is at most a linear function of the original
file length times the numeric address width. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry
open WordSimulation WordSimulation.MultiTape OrdinarySource OrdinaryFile.Writer DefinitionalCNF
open PublicTree.Width (unary)

def charge (a : ℕ) : Token→ℕ | .single _=>1 | .pair _=>2 | .word _=>2*a+3
def Loaded (f : ℤ→Option Token) (p : ℤ) (xs : List Token) := ∀j : Fin xs.length,f (p+j.val)=some (xs.get j)

theorem pair_action (b : Bool) (x : Option Token) (y : Option Bool) :
    action (.pair b) x y=⟨.scan,1,1,some (.bit b)⟩ := rfl

theorem item (f : ℤ→Option Token) (a : ℕ) (p : ℤ) (ys : List Tag) (x : Token) (h : f p=some x) :
    Streaming.Runs expansion f (unary a) ⟨.scan,p,0,ys⟩ (charge a x) ⟨.scan,p+1,0,ys++expand a x⟩ := by
  cases x with
  | single b=>simpa [expansion,Streaming.next,action,h,charge,expand,displacement] using Streaming.single expansion f (unary a) ⟨.scan,p,0,ys⟩
  | pair b=>
    have A : Streaming.Runs expansion f (unary a) ⟨.scan,p,0,ys⟩ 1 ⟨.pair b,p+1,0,ys++[.bit true]⟩:=by
      simpa [expansion,Streaming.next,action,h,displacement] using Streaming.single expansion f (unary a) ⟨.scan,p,0,ys⟩
    have B : Streaming.Runs expansion f (unary a) ⟨.pair b,p+1,0,ys++[.bit true]⟩ 1 ⟨.scan,p+1,0,(ys++[.bit true])++[.bit b]⟩:=by
      have S:=Streaming.single expansion f (unary a) ⟨.pair b,p+1,0,ys++[.bit true]⟩
      apply S.trans
      apply congrArg (Streaming.config expansion f (unary a))
      change (let r:=action (.pair b) (f (p+1)) (unary a 0); (⟨r.mode,p+1+displacement r.left,0+displacement r.right,(ys++[.bit true])++r.put.toList⟩ : Streaming.State Mode Tag))=_
      rw [pair_action]
      simp [displacement]
    have chain:=A.chain expansion B
    simpa only [charge,expand,List.append_assoc,List.cons_append,List.nil_append] using chain
  | word b=>
    have A : Streaming.Runs expansion f (unary a) ⟨.scan,p,0,ys⟩ 1 ⟨.forward b,p+1,1,ys++[.bit true]⟩:=by
      simpa [expansion,Streaming.next,action,h,displacement] using Streaming.single expansion f (unary a) ⟨.scan,p,0,ys⟩
    have W:=width_pass f a b (p+1) (ys++[Tag.bit true])
    have n : charge a (.word b)=1+(2*a+2):=by simp [charge];omega
    have out : ys++expand a (.word b)=(ys++[.bit true])++payload a b:=by simp [expand,List.append_assoc]
    unfold Streaming.Runs at A W ⊢
    rw [n,RecordSource.Printer.run_add,A,out]
    exact W

theorem consume (f : ℤ→Option Token) (a : ℕ) (p : ℤ) (ys : List Tag) (xs : List Token) (h : Loaded f p xs) :
    Streaming.Runs expansion f (unary a) ⟨.scan,p,0,ys⟩ (xs.map (charge a)).sum ⟨.scan,p+xs.length,0,ys++xs.flatMap (expand a)⟩ := by
  induction xs generalizing p ys with
  | nil=>simp [Streaming.Runs,MultiTape.run]
  | cons x xs ih=>
    have first : f p=some x:=by simpa using h ⟨0,by simp⟩
    have tail : Loaded f (p+1) xs := by
      intro j
      have eq : p+1+j.val=p+(j.succ.val:ℤ):=by change p+1+(j.val:ℤ)=p+((j.val+1:ℕ):ℤ);push_cast;omega
      rw [eq];exact h j.succ
    have pos : p+1+xs.length=p+(x::xs).length:=by simp;omega
    simpa only [pos,List.map_cons,List.sum_cons,List.flatMap_cons,List.append_assoc] using
      (item f a p ys x first).chain expansion (ih (p+1) (ys++expand a x) tail)

def tokenTape (xs : List Token) (z : ℤ) : Option Token := if z<0 then none else xs[z.toNat]?
def duration (a : ℕ) (xs : List Token) := (xs.map (charge a)).sum+1

theorem expansion_run (a : ℕ) (xs : List Token) :
    Streaming.Runs expansion (tokenTape xs) (unary a) ⟨.scan,0,0,[]⟩ (duration a xs) ⟨.done,xs.length,0,xs.flatMap (expand a)++[.stop]⟩ := by
  have h : Loaded (tokenTape xs) 0 xs:=by intro j;simp [tokenTape]
  have end_ : tokenTape xs xs.length=none:=by simp [tokenTape]
  have A : Streaming.Runs expansion (tokenTape xs) (unary a) ⟨.scan,0,0,[]⟩ (xs.map (charge a)).sum ⟨.scan,xs.length,0,xs.flatMap (expand a)⟩:=by
    simpa using consume (tokenTape xs) a 0 [] xs h
  have B : Streaming.Runs expansion (tokenTape xs) (unary a) ⟨.scan,xs.length,0,xs.flatMap (expand a)⟩ 1 ⟨.done,xs.length,0,xs.flatMap (expand a)++[.stop]⟩:=by
    simpa [expansion,Streaming.next,action,end_,displacement] using
      Streaming.single expansion (tokenTape xs) (unary a) ⟨.scan,xs.length,0,xs.flatMap (expand a)⟩
  exact A.chain expansion B

theorem cost (a : ℕ) (xs : List Token) : duration a xs≤xs.length*(2*a+3)+1 := by
  have one (x : Token) : charge a x≤2*a+3:=by cases x <;> simp only [charge] <;> omega
  apply Nat.add_le_add_right
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul xs.length]
    have :=one x;omega

theorem time_file (s : Shape V) (F : CNF V) (a : ℕ) :
    duration a (grammar (erased s) (F.map List.length))≤(cells s F a).length*(2*a+3)+1 := by
  have one (x : Token) : 1≤(expand a x).length:=by cases x <;> simp [expand]
  have den (xs : List Token) : xs.length≤(xs.flatMap (expand a)).length:=by
    induction xs with
    | nil=>rfl
    | cons x xs ih=>simp only [List.length_cons,List.flatMap_cons,List.length_append];have :=one x;omega
  have h:=den (grammar (erased s) (F.map List.length))
  rw [actual,List.length_map] at h
  exact (cost ..).trans (by gcongr)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.expansion_run
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.time_file
