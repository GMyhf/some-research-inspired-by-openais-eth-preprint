import Paper7.NativeValueMenuCodec

/-! The unique zero tuple exists for every source menu. It supplies a
real typed ticket for rejected guesses without contributing extra
accepting paths. Its entire guessed bit word is physically all zero. -/
noncomputable section
namespace Paper7.NativeValueOracle.MenuCodec
open NativeDfsControl NativeDfsControl.Files NativeDfsBudget
open scoped BigOperators

def blank (f:Frame_):Guess f:=ChoiceGrid.write grid f (fun _=>0)
theorem blank_words (f:Frame_):blank f=fun _=>false:=by funext i;simp [blank,ChoiceGrid.write]
theorem blank_accepted (f:Frame_):yes f (blank f)=true:=by
  let eq (i:Fin f.weights.length):ChoiceGrid.value grid ⟨⟨f,blank f⟩,i⟩=0:=ChoiceGrid.recovered grid f (fun _=>0) i (Nat.zero_le _)
  have good:=ChoiceGrid.good grid f (fun _=>0) (fun _=>Nat.zero_le _)
  change decide (ChoiceGrid.All grid ⟨f,blank f⟩ ∧ (∑i:Fin f.weights.length,ChoiceGrid.value grid ⟨⟨f,blank f⟩,i⟩)≤f.m ∧
    (∑i:Fin f.weights.length,f.weights.get i*ChoiceGrid.value grid ⟨⟨f,blank f⟩,i⟩)≤f.n)=true
  apply decide_eq_true;refine ⟨good,?_,?_⟩ <;>simp only [eq,Nat.mul_zero,Finset.sum_const_zero,Nat.zero_le]

def screened (f:Frame_) (x:Guess f):{x:Guess f//yes f x=true}:=
  if h:yes f x=true then ⟨x,h⟩ else ⟨blank f,blank_accepted f⟩
def pick (f:Frame_) (x:Guess f):f.Pick:=decoded f (screened f x)
theorem screen_code (f:Frame_) (p:f.Pick):pick f (code f p)=p:=by
  unfold pick screened;rw [dif_pos (code_yes f p)];exact (equiv f).apply_symm_apply p

end Paper7.NativeValueOracle.MenuCodec
#print axioms Paper7.NativeValueOracle.MenuCodec.screen_code
