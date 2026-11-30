import Paper7.DegreeThreePlaneChain
import Paper7.DegreeThreeXorStructure

/-! One drawn exclusive-or line crossing an arbitrary ordered list of
compulsory real segments. Its k split parallel pairs and k+1 genuine XOR
ladders give an exact named-tour bijection, with linear growth. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Passage
open Series
open scoped Classical
variable {L:Type} {k:ℕ}
def from_ (t:L):Fin (k+1)→Labels L k:=Fin.cases (keep k t) (fun j=>shade k j false)
def to_ (b:L):Fin (k+1)→Labels L k:=Fin.lastCases (keep k b) (fun j=>shade k j true)
def kind (t:L):(k:ℕ)→Labels L k→Bool
  | 0,l=>decide (l≠t)
  | n+1,u=>u.elim (kind t n) id
private theorem oldKind (t u:L) (k:ℕ):kind t k (keep k u)=decide (u≠t):=by
  induction k with
  | zero=>rfl
  | succ k ih=>exact ih
private theorem shadeKind (t:L) (k:ℕ) (j:Fin k) (b:Bool):kind t k (shade k j b)=b:=by
  induction k with
  | zero=>exact Fin.elim0 j
  | succ k ih=>
    refine Fin.lastCases ?_ (fun i=>?_) j
    · unfold shade;rw [Fin.lastCases_last];rfl
    · unfold shade;rw [Fin.lastCases_castSucc];exact ih i
theorem separate (t b:L) (ne:t≠b) (j:Fin (k+1)):from_ t j≠to_ b j:=by
  have a:kind t k (from_ t j)=false:=by
    refine Fin.cases ?_ (fun u=>?_) j
    · exact (oldKind t t k).trans (by simp)
    · exact shadeKind t k u false
  have c:kind t k (to_ b j)=true:=by
    refine Fin.lastCases ?_ (fun u=>?_) j
    · unfold to_;rw [Fin.lastCases_last,oldKind];exact decide_eq_true ne.symm
    · unfold to_;rw [Fin.lastCases_castSucc];exact shadeKind t k u true
  intro eq;exact Bool.false_ne_true (a.symm.trans ((congrArg (kind t k) eq).trans c))

def line (k:ℕ) (t b:L) (ne:t≠b):List (Wired.Pair (Labels L k)):=
  List.ofFn (fun j:Fin (k+1)=>⟨(from_ t j,to_ b j),separate t b ne j⟩)

variable (W:Wired L) (track:ℕ→L) (R:Result W track k) (t b:L) (ne:t≠b)
def output (k:ℕ):Wired (Labels L k):=(deck W track k).compile (line k t b ne)
private theorem old_bit (z:W.G.Tour×(Fin k→Bool)) (l:L):
    Five.bit (R.tours z) ((deck W track k).signal (keep k l))=Five.bit z.1 (W.signal l):=
  Five.bit_eq _ _ _ ((R.old z l).trans decide_eq_true_iff.symm)
private theorem lead (z:W.G.Tour×(Fin k→Bool)) (j:Fin (k+1)):
    Five.bit (R.tours z) ((deck W track k).signal (from_ t j))=beforeBit (Five.bit z.1 (W.signal t)) z.2 j:=by
  refine Fin.cases (old_bit W track R z t) (fun u=>?_) j
  apply Five.bit_eq;change (R.tours z).Uses ((deck W track k).signal (shade k u false)) ↔ (!(z.2 u))=true
  rw [R.color];cases z.2 u <;>decide
private theorem trail (z:W.G.Tour×(Fin k→Bool)) (j:Fin (k+1)):
    Five.bit (R.tours z) ((deck W track k).signal (to_ b j))=afterBit (Five.bit z.1 (W.signal b)) z.2 j:=by
  refine Fin.lastCases ?_ (fun u=>?_) j
  · unfold to_ afterBit;rw [Fin.lastCases_last,Fin.lastCases_last];exact old_bit W track R z b
  · unfold to_ afterBit;rw [Fin.lastCases_castSucc,Fin.lastCases_castSucc]
    exact Five.bit_eq _ _ _ (R.color z u true)

theorem characterized (z:W.G.Tour×(Fin k→Bool)):
    (deck W track k).Accepts (line k t b ne) (R.tours z) ↔
      Five.bit z.1 (W.signal b)=(!(Five.bit z.1 (W.signal t))) ∧ z.2=(fun _=> !(Five.bit z.1 (W.signal t))):=by
  rw [←constant]
  have link_ (j:Fin (k+1)):
      XorGraph.Exclusive (deck W track k).G ((deck W track k).signal (from_ t j)) ((deck W track k).signal (to_ b j)) (R.tours z) ↔
        beforeBit (Five.bit z.1 (W.signal t)) z.2 j≠afterBit (Five.bit z.1 (W.signal b)) z.2 j:=by
    rw [Five.xor_,lead W track R t z j,trail W track R b z j]
  constructor
  · intro h j;exact (link_ j).mp (h _ (List.mem_ofFn.mpr ⟨j,rfl⟩))
  · intro h q mem;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem;exact (link_ j).mpr (h j)

def painted (z:W.G.Tour):Fin k→Bool:=fun _=> !(Five.bit z (W.signal t))
def filled:Five.Old W t b≃{z:W.G.Tour×(Fin k→Bool)//(deck W track k).Accepts (line k t b ne) (R.tours z)} where
  toFun x:=⟨(x.val,painted W t x.val),(characterized W track R t b ne _).mpr ⟨(Five.boundary W t b x.val).mp x.property,rfl⟩⟩
  invFun z:=⟨z.val.1,(Five.boundary W t b _).mpr ((characterized W track R t b ne _).mp z.property).1⟩
  left_inv _:=rfl
  right_inv z:=Subtype.ext (Prod.ext rfl ((characterized W track R t b ne _).mp z.property).2.symm)
def beforeCompile:Five.Old W t b≃(deck W track k).Solutions (line k t b ne):=
  (filled W track R t b ne).trans (Equiv.subtypeEquiv R.tours (fun _=>Iff.rfl))
def solved:Five.Old W t b≃(output W track t b ne k).G.Tour:=
  (beforeCompile W track R t b ne).trans ((deck W track k).compileEquiv (line k t b ne))
theorem keeps (z:Five.Old W t b) (l:L):
    ((solved W track R t b ne) z).Uses ((output W track t b ne k).signal (keep k l))↔z.val.Uses (W.signal l):=
  ((deck W track k).compiled_signal (line k t b ne) (beforeCompile W track R t b ne z) (keep k l)).trans (R.old _ l)

private theorem count_ (k:ℕ):Fintype.card (deck W track k).V=Fintype.card W.V+2*k:=by
  induction k with
  | zero=>simp [deck]
  | succ k ih=>
    change Fintype.card ((deck W track k).V⊕Fin 2)=_
    rw [Fintype.card_sum,Fintype.card_fin,ih];omega
theorem vertices (k:ℕ):Fintype.card (output W track t b ne k).V=Fintype.card W.V+10*k+8:=by
  unfold output;rw [Wired.vertices,count_]
  simp only [line,List.length_ofFn];omega
end Paper7.DegreeThreeHamiltonian.PlaneCross.Passage
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Passage.solved
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Passage.vertices
