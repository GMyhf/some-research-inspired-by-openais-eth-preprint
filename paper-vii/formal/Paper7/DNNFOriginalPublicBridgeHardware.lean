import Paper7.DNNFOriginalPublicStableBridge
import Paper7.NativeBinaryMemory

/-! The two-phase forget bridge runs on a single ordinary machine fed
only the two finite ordered name-bank words and three public sizes. It
computes the original compact difference and the selected partial bag. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter
open BitStream NativeBinary SourceTape SourceTape.BagSource BagScan
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Origins.Operand Interpreter

def bytes (xs : List (Fin m)) (w : ℕ):=
  let r:=addressWidth m+1
  List.ofFn (fun i : Fin (w*r)=>packed xs (i.val/r) (i.val%r))

theorem word_length (xs : List (Fin m)) (w : ℕ) : (bytes xs w).length=w*(addressWidth m+1):=by simp only [bytes,List.length_ofFn]

theorem subword (left data right : Tape) : NativeBinary.view (memory (left++data++right)) left.length data.length=data:=by
  have inside_:=memory_view (left++data++right)
  have start_:=(view_split _ 0 (left++data) right inside_).1
  simpa only [Nat.zero_add] using (view_split _ 0 left data start_).2

theorem original_bank (xs : List (Fin m)) (w : ℕ) (left right : Tape) :
    BankAt (memory (left++bytes xs w++right)) left.length w xs:=by
  let a:=addressWidth m
  let r:=a+1
  let Y:=memory (left++bytes xs w++right)
  have all_:=subword left (bytes xs w) right
  rw [word_length] at all_
  have at_:=view_field Y left.length (w*r) (fun i=>packed xs (i.val/r) (i.val%r)) all_
  intro u hu j hj
  have bound : u*r+j<w*r:=by
    have hi:=Nat.mul_le_mul_right r hu;rw [Nat.succ_mul] at hi;change j<r at hj;omega
  have stored:=at_ ⟨u*r+j,bound⟩
  have part:=BooleanTree.Cuboid.radix u j r hj
  simpa only [cell,location,Nat.add_assoc,part.1,part.2] using stored

def widthTerm : Term 3:=.var 0
def aTerm : Term 3:=.var 1
def ageTerm : Term 3:=.var 2
def bankWidth : Term 3:=widthTerm.times (inc aTerm)
def workspace : Term 3:=bankWidth.plus bankWidth
def machineCode : Family 3:=bridge zero bankWidth workspace widthTerm aTerm ageTerm

def params (w a h : ℕ) : Fin 3→ℕ:=![w,a,h]
def originalBytes (C P : Finset (Fin m)) (w : ℕ):=bytes (Coordinates.listing (Equiv.refl _) C).values w++bytes (Coordinates.listing (Equiv.refl _) P).values w

theorem physical : ∃K e : ℕ,∀{m : ℕ} (C P : Finset (Fin m)) (w h : ℕ),C.card≤w→P.card≤w→h≤w→
    let v:=params w (addressWidth m) h
    let D:=diffNames (Equiv.refl _) C P
    let M:=memory (originalBytes C P w)
    ∃t,t≤K*(w+addressWidth m+1)^e ∧ let out:=fun z=>Origins.Memory.outputBit machineCode v M t z
    BankAt out ((outputTerm workspace widthTerm aTerm).eval v) w D ∧
    BankAt out ((outputTerm (endTerm workspace widthTerm aTerm) widthTerm aTerm).eval v) w
      (Coordinates.listing (Equiv.refl _) (C\(D.take h).toFinset)).values ∧ Origins.Memory.stopped machineCode v M t:=by
  obtain ⟨K,e,machine⟩:=Origins.Memory.execute_family machineCode
  refine ⟨K,e,?_⟩;intro m C P w h fitsP fitsQ age
  let ax:=addressWidth m
  let v:=params w ax h
  let xs:=(Coordinates.listing (Equiv.refl (Fin m)) C).values
  let ys:=(Coordinates.listing (Equiv.refl (Fin m)) P).values
  let M:=memory (originalBytes C P w)
  have prv:BankAt M 0 w xs:=by simpa only [List.nil_append,List.length_nil] using original_bank xs w [] (bytes ys w)
  have nx:BankAt M (w*(ax+1)) w ys:=by simpa only [List.append_nil,word_length] using original_bank ys w (bytes xs w) []
  have wordSize:bankWidth.eval v=w*(ax+1):=Term.times_value ..
  have cap:workspace.eval v=w*(ax+1)+w*(ax+1):=by change bankWidth.eval v+bankWidth.eval v=_;rw [wordSize]
  have positions (i : Fin 3):v i≤w+ax:=by
    fin_cases i <;> first | exact Nat.le_add_right .. | exact Nat.le_add_left .. | exact age.trans (Nat.le_add_right ..)
  obtain ⟨t,ht,mem,halt⟩:=machine v (w+ax) positions M
  have H:=normalized zero bankWidth workspace widthTerm aTerm ageTerm v M C P rfl age fitsP fitsQ prv (wordSize ▸ nx)
    (by rw [cap];change 0+w*(ax+1)≤_;omega) (by rw [cap,wordSize];exact le_rfl)
  exact ⟨t,ht,fun i hi j hj=>(mem _).trans (H.1 i hi j hj),fun i hi j hj=>(mem _).trans (H.2.1 i hi j hj),halt⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter.physical
