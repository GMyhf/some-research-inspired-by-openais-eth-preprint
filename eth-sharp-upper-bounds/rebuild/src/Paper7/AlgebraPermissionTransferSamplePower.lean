import Paper7.AlgebraPermissionTransferFactorBank

/-! Generate one original transfer sample from its three public
indices. The program starts with a single stored unit and creates
all signed factors, initial entries, and every intermediate product. -/
namespace Paper7.PermissionTransferSamplePower
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianRectangle PermissionTransferCompute PermissionTransferFourRows PermissionTransferFourPower PermissionClausePath

def loadAt (w d:ℕ):=atSlot w d 3
def stop (w d k₀ k₁ k₂:ℕ):=atSlot w (atSlot w (atSlot w (loadAt w d) (2*k₀)) (2*k₁)) (2*k₂)
def code_ (w one d k₀ k₁ k₂:ℕ):List Row:=let a:=loadAt w d
  let b:=atSlot w a (2*k₀);let c:=atSlot w b (2*k₁)
  PermissionTransferFactorBank.code_ w one d 4++PermissionTransferFourPower.code_ w a (atSlot w d 0) one (2*k₀)++
  PermissionTransferFourPower.code_ w b (atSlot w d 1) one (2*k₁)++PermissionTransferFourPower.code_ w c (atSlot w d 2) one (2*k₂)

def stopT (w d k₀ k₁ k₂:Term u):Term u:=let twice (k:Term u):=(Term.constant 2).times k
  slotT w (slotT w (slotT w (slotT w d (.constant 3)) (twice k₀)) (twice k₁)) (twice k₂)
def emit (w one d k₀ k₁ k₂:Term u):Family u:=let twice (k:Term u):=(Term.constant 2).times k
  let a:=slotT w d (.constant 3);let b:=slotT w a (twice k₀);let c:=slotT w b (twice k₁)
  .seq (.seq (.seq (PermissionTransferFactorBank.emit w one d (.constant 4)) (PermissionTransferFourPower.emit w a (slotT w d (.constant 0)) one (twice k₀)))
    (PermissionTransferFourPower.emit w b (slotT w d (.constant 1)) one (twice k₁)))
    (PermissionTransferFourPower.emit w c (slotT w d (.constant 2)) one (twice k₂))

theorem stopped (w d k₀ k₁ k₂:Term u) (p:Fin u→ℕ):(stopT w d k₀ k₁ k₂).eval p=
    stop (w.eval p) (d.eval p) (k₀.eval p) (k₁.eval p) (k₂.eval p):=by
  simp only [stopT,slotT,Term.plus,Term.times_value,Term.eval,Bin.eval,stop,loadAt,atSlot]

theorem printed (w one d k₀ k₁ k₂:Term u) (p:Fin u→ℕ):(emit w one d k₀ k₁ k₂).rows p=
    code_ (w.eval p) (one.eval p) (d.eval p) (k₀.eval p) (k₁.eval p) (k₂.eval p):=by
  simp only [emit,Family.rows,PermissionTransferFactorBank.printed,PermissionTransferFourPower.printed,slotT,
    Term.plus,Term.times_value,Term.eval,Bin.eval,code_,loadAt,atSlot]

def Stock (w one d:ℕ) (m:ℤ→Bool):Prop:=view m one w=encode w (1:Word w) ∧
  ∀i:Fin 3,Holds w (atSlot w d i) m (factor i)

theorem phase (w one d a n:ℕ) (m:ℤ→Bool) (v:Four) (i:Fin 3) (room:loadAt w d≤a) (fit:one+w≤d)
    (stock:Stock w one d m) (src:Holds w a m v):
    let R:=rows 0 m (PermissionTransferFourPower.code_ w a (atSlot w d i) one n)
    (∀j:ℕ,j<d → R j=m j) ∧ Stock w one d R ∧ Holds w (atSlot w a n) R (power v (factor i) n):=by
  have f (j:Fin 3):atSlot w d j+w*4≤a:=by
    rw [next_];exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ j.isLt) _).trans room
  have da:d≤a:=(Nat.le_add_right _ _).trans room
  obtain ⟨low,res⟩:=PermissionTransferFourPower.value w a _ one n m v _ (f i) (fit.trans da) src (stock.2 i) stock.1
  let out:=rows 0 m (PermissionTransferFourPower.code_ w a (atSlot w d i) one n)
  have a':a≤a+w*4:=Nat.le_add_right ..
  exact ⟨fun j hj=>low j (hj.trans_le (da.trans a')),⟨(below_view m out _ one w low ((fit.trans da).trans a')).trans stock.1,
    fun j=>PermissionGaussianRectangle.keep ((f j).trans a') _ _ _ low (stock.2 j)⟩,res⟩

theorem appended (v:Four) (l r:List (Fin 3)):iterate v (l++r)=iterate (iterate v l) r:=by
  induction l generalizing v with
  | nil=>rfl
  | cons i l ih=>exact ih (mul v (factor i))

theorem repeated (v:Four) (i:Fin 3) (n:ℕ):iterate v (List.replicate n i)=power v (factor i) n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [List.replicate_succ',appended,ih];rfl

theorem value (w one d k₀ k₁ k₂:ℕ) (m:ℤ→Bool) (fit:one+w≤d) (unit_:view m one w=encode w (1:Word w)):
    let R:=rows 0 m (code_ w one d k₀ k₁ k₂)
    (∀j:ℕ,j<d → R j=m j) ∧ Holds w (stop w d k₀ k₁ k₂) R (iterate start (letters k₀ k₁ k₂)):=by
  let a:=loadAt w d;let b:=atSlot w a (2*k₀);let c:=atSlot w b (2*k₁)
  let m₀:=rows 0 m (PermissionTransferFactorBank.code_ w one d 4)
  let m₁:=rows 0 m₀ (PermissionTransferFourPower.code_ w a (atSlot w d 0) one (2*k₀))
  let m₂:=rows 0 m₁ (PermissionTransferFourPower.code_ w b (atSlot w d 1) one (2*k₁))
  obtain ⟨low,bank⟩:=PermissionTransferFactorBank.value w one d 4 m fit unit_
  have stock:Stock w one d m₀:=by
    refine ⟨(below_view m m₀ d one w low fit).trans unit_,?_⟩
    intro i;fin_cases i <;> first | exact bank 0 (by decide) | exact bank 1 (by decide) | exact bank 2 (by decide)
  have start_:Holds w a m₀ start:=bank 3 (by decide)
  obtain ⟨l₁,s₁,v₁⟩:=phase w one d a (2*k₀) m₀ start 0 le_rfl fit stock start_
  have ab:a≤b:=Nat.le_add_right ..
  obtain ⟨l₂,s₂,v₂⟩:=phase w one d b (2*k₁) m₁ _ 1 ab fit s₁ v₁
  have bc:b≤c:=Nat.le_add_right ..
  obtain ⟨l₃,_,v₃⟩:=phase w one d c (2*k₂) m₂ _ 2 (ab.trans bc) fit s₂ v₂
  simp only [code_,rows_append,letters,appended,repeated]
  exact ⟨fun j hj=>(l₃ j hj).trans ((l₂ j hj).trans ((l₁ j hj).trans (low j hj))),v₃⟩

#print axioms printed
#print axioms value
end Paper7.PermissionTransferSamplePower
