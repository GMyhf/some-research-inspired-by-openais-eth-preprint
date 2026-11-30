import Paper7.DNNFOriginalPublicClauseMatch

/-! Public control emits a literal-slot equality test for runtime width
and offsets. Its eight register heads count each copied unary operand. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
open WordSimulation WordSimulation.MultiTape WordSimulation.MultiTape.CounterCode Stmt

def startRefs : List (RefOp 8):=gateRefs 1 1 2 (Flat.mask (fun b _=>b))
def pairRefs : List (RefOp 8):=gateRefs 0 1 3 (Flat.mask (·==·))++gateRefs 2 3 2 (Flat.mask (· && ·))
def compareDigit : Stmt RecordSource.Sym 8:=.seq (requests 6 7 pairRefs) Compare.bump
def writer : Stmt RecordSource.Sym 8:=
  .seq Compare.prep (.seq (requests 6 7 startRefs) (.seq (.inc 1) (.loop 5 compareDigit)))
def digitFee (t : ℕ):=6*(10*(t+2)+5)+4
def work (t a : ℕ):=14*t+7+(30*t+16+(1+((1+digitFee t)*a+1)))

theorem write_start (x f t a : ℕ) (os : List RecordSource.Sym) :
    Does (requests 6 7 startRefs) (Compare.active x f t a os) (20*f+10*t+16)
      (Compare.active x f t a (os++Compare.file (matchRows x f t 0))):=by
  let S:=Compare.active x f t a os
  have h:=requested S 6 7 startRefs (by decide) rfl rfl (by simp [startRefs,gateRefs])
  have price : billing S.reg startRefs=20*f+10*t+16:=by change (10*f+5)+(10*f+5+((10*t+5)+0))+1=_;omega
  rw [price] at h;exact h

theorem write_digit (x y t j : ℕ) (os : List RecordSource.Sym) :
    let S:=Compare.active x y t (j+1) os
    Does compareDigit S (billing S.reg pairRefs+3) (Compare.active (x+1) (y+1) t j (os++Compare.file (digits x y t))):=by
  let S:=Compare.active x y t (j+1) os
  have remove : ∀op∈pairRefs,op.1≠6 ∧ op.1≠7:=by simp [pairRefs,gateRefs]
  have first_ : Does (requests 6 7 pairRefs) S (billing S.reg pairRefs)
      (Compare.active x y t (j+1) (os++Compare.file (digits x y t))):=requested S 6 7 pairRefs (by decide) rfl rfl remove
  exact Does.seq first_ (Compare.bumped ..)

theorem generated (x f t a : ℕ) (hx : x+a≤t) (hf : f+1+a≤t) (os : List RecordSource.Sym) :
    ∃u,u≤work t a ∧ Does writer (Compare.cold x f t a os) u
      (Compare.active (x+a) (f+1+a) t 0 (os++Compare.file (matchRows x f t a))) :=by
  let prefix_:=fun j=>os++Compare.file (matchRows x f t j)
  let path:=fun j=>Compare.active (x+(a-j)) (f+1+(a-j)) t j (prefix_ (a-j))
  have once (j : ℕ) (small : j<a) : ∃v,v≤digitFee t ∧ Does compareDigit (path (j+1)) v (path j):=by
    let d:=a-(j+1)
    let S:=Compare.active (x+d) (f+1+d) t (j+1) (prefix_ d)
    have priced:=Compare.fee S.reg pairRefs (t+2) (fun i=>by fin_cases i <;> simp [S,Compare.active,d] <;> omega)
    change billing S.reg pairRefs≤6*(10*(t+2)+5)+1 at priced
    have delta : d+1=a-j:=by dsimp [d];omega
    have end_ : prefix_ d++Compare.file (digits (x+d) (f+1+d) t)=prefix_ (a-j):=by
      rw [←delta];simp [prefix_,matchRows,Compare.add_file,List.append_assoc]
    have h:=write_digit (x+d) (f+1+d) t j (prefix_ d)
    rw [end_,show x+d+1=x+(a-j) from by omega,show f+1+d+1=f+1+(a-j) from by omega] at h
    exact ⟨billing S.reg pairRefs+3,by unfold digitFee;omega,h⟩
  obtain ⟨v,hv,loop⟩:=bounded_countdown 5 compareDigit path a (digitFee t) (fun _ _=>rfl) once
  have first_:=write_start x f t a os
  let S:=Compare.active x f t a (prefix_ 0)
  have inc_ : Does (.inc 1) S 1 (S.set 1 (f+1)):=Does.inc ..
  have set_ : S.set 1 (f+1)=path a:=by
    apply Store.extensional
    · intro i;fin_cases i <;> simp [S,path,Compare.active,Store.set,update]
    · simp [S,path,Compare.active,Store.set]
  have last : path 0=Compare.active (x+a) (f+1+a) t 0 (prefix_ a):=by simp [path]
  rw [set_] at inc_
  rw [last] at loop
  have run:=Does.seq (Compare.prepared x f t a os) (Does.seq first_ (Does.seq inc_ loop))
  exact ⟨_,by unfold work;omega,run⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan.generated
