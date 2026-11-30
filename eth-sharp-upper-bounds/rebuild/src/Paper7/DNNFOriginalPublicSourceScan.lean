import Paper7.DNNFOriginalPublicSourceDirectory

/-! Actually print each requested source address by scanning and returning
the counter head. Fixed grammar bits cost one step and create no input
port. The first blank receives its own last, explicitly tagged record. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory
open WordSimulation WordSimulation.MultiTape

def field : Tag→Bool | .bit _=>false | _=>true
def record (x : Tag×ℕ) := Mark.start x.1::(List.replicate x.2 .tick++[.seal])
def charge (n : ℕ) (x : Tag) := if field x then 2*n+3 else 1
def finish (x : Tag) : Phase := if x=.stop then .done else .main

theorem item (f : ℤ→Tag) (n : ℕ) (x : Tag) (h : f n=x) (ys : List Mark) :
    Runs f (state .main n n 0 ys) (charge n x)
      (state (finish x) (n+1) (n+1) 0 (ys++if field x then record (x,n) else [])) := by
  by_cases selected : field x=true
  · let marks:=ys++[Mark.start x]
    let line:=marks++List.replicate n .tick
    have begin_ : decision .main (f n) (origin n) (origin 0)=⟨.down,1,1,1,some (.start x)⟩:=by rw [h];cases x <;> simp_all [field,decision]
    have A : Runs f (state .main n n 0 ys) 1 (state .down n n 0 marks):=by
      simpa [marks,displacement] using stepped f _ _ _ _ _ _ begin_
    have B : Runs f (state .down n n 0 marks) n (state .down n 0 n line):=by simpa [line] using drain f n 0 n marks
    have mid : decision .down (f n) (origin 0) (origin n)=⟨.home,1,1,1,none⟩:=rfl
    have C : Runs f (state .down n 0 n line) 1 (state .home n 0 n line):=by simpa [displacement] using stepped f _ _ _ _ _ _ mid
    have D : Runs f (state .home n 0 n line) n (state .home n n 0 line):=by simpa using restore f n 0 n line
    have end_ : decision .home (f n) (origin n) (origin 0)=⟨finish x,2,2,1,some .seal⟩:=by rw [h];rfl
    have E : Runs f (state .home n n 0 line) 1 (state (finish x) (n+1) (n+1) 0 (line++[.seal])):=by
      simpa [displacement] using stepped f _ _ _ _ _ _ end_
    have chain:=((((A.chain driver B).chain driver C).chain driver D).chain driver E)
    have time : 1+n+1+n+1=2*n+3:=by omega
    simpa only [time,charge,selected,if_true,line,marks,record,List.append_assoc,List.cons_append,List.nil_append] using chain
  · match x with
    | .bit b=>
      have eq : decision .main (f n) (origin n) (origin 0)=⟨.main,2,2,1,none⟩:=by rw [h];rfl
      simpa [charge,field,finish,displacement] using stepped f _ _ _ _ _ _ eq
    | .bag|.literal|.polarity|.stop=>simp [field] at selected

def entries : ℕ→List Tag→List (Tag×ℕ)
  | _,[]=>[]
  | p,x::xs=>(if field x then [(x,p)] else [])++entries (p+1) xs

def work : ℕ→List Tag→ℕ
  | _,[]=>0
  | p,x::xs=>charge p x+work (p+1) xs

def Loaded (f : ℤ→Tag) (p : ℕ) (xs : List Tag) := ∀j : Fin xs.length,f ((p+j.val:ℕ):ℤ)=xs.get j

theorem consume (f : ℤ→Tag) (p : ℕ) (xs : List Tag) (ys : List Mark)
    (h : Loaded f p xs) (live : Tag.stop∉xs) :
    Runs f (state .main p p 0 ys) (work p xs) (state .main (p+xs.length:ℕ) (p+xs.length:ℕ) 0 (ys++(entries p xs).flatMap record)) := by
  induction xs generalizing p ys with
  | nil=>simp [Runs,Cursors.Runs,MultiTape.run,work,entries]
  | cons x xs ih=>
    have front : f p=x:=by simpa using h ⟨0,by simp⟩
    have tail : Loaded f (p+1) xs:=by
      intro j
      have eq : p+1+j.val=p+j.succ.val:=by simp;omega
      rw [eq];exact h j.succ
    have nz : x≠.stop:=fun e=>live (by simp [e])
    have rest : Tag.stop∉xs:=fun m=>live (List.mem_cons_of_mem _ m)
    let partial_:=ys++if field x then record (x,p) else []
    have A : Runs f (state .main p p 0 ys) (charge p x) (state .main (p+1:ℕ) (p+1:ℕ) 0 partial_):=by
      simpa [finish,nz,partial_] using item f p x front ys
    have B:=ih (p+1) partial_ tail rest
    have pos : p+1+xs.length=p+(x::xs).length:=by simp;omega
    have eq : ((if field x then [(x,p)] else []) : List (Tag×ℕ)).flatMap record=(if field x then record (x,p) else []):=by cases field x <;> simp
    simpa only [work,entries,List.flatMap_append,eq,pos,partial_,List.append_assoc] using A.chain driver B

theorem complete (f : ℤ→Tag) (xs : List Tag) (h : Loaded f 0 xs) (live : Tag.stop∉xs) (eof : f xs.length=.stop) :
    Runs f (state .main 0 0 0 []) (work 0 xs+(2*xs.length+3))
      (state .done (xs.length+1:ℕ) (xs.length+1:ℕ) 0 (((entries 0 xs)++[(Tag.stop,xs.length)]).flatMap record)) := by
  have A : Runs f (state .main 0 0 0 []) (work 0 xs) (state .main xs.length xs.length 0 ((entries 0 xs).flatMap record)):=by
    simpa using consume f 0 xs [] h live
  have E:=item f xs.length .stop eof ((entries 0 xs).flatMap record)
  simpa [finish,charge,field] using A.chain driver E

theorem cost (p : ℕ) (xs : List Tag) : work p xs≤xs.length*(2*(p+xs.length)+3) := by
  induction xs generalizing p with
  | nil=>simp [work]
  | cons x xs ih=>
    have h:=ih (p+1)
    have pos : p+1+xs.length=p+(x::xs).length:=by simp;omega
    rw [pos] at h
    have bit : charge p x≤2*(p+(x::xs).length)+3:=by unfold charge;split <;> omega
    change charge p x+work (p+1) xs≤(xs.length+1)*(2*(p+(x::xs).length)+3)
    rw [Nat.succ_mul];omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory.complete
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.Directory.cost
