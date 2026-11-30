import Paper7.DNNFOriginalPublicSourceGrammar

/-! A fixed transducer expands one bag or literal occurrence into the
original address-width field using a reusable unary width input. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry
open WordSimulation WordSimulation.MultiTape OrdinaryFile.Writer
open PublicTree.Width (unary)

inductive Mode where | scan | pair (b : Bool) | forward (b : Bool) | back | done

def number (enc : X→Fin (2^b)) (dec : Fin (2^b)→X) (inv : ∀x,dec (enc x)=x) : Streaming.Alphabet X b where
  put x:=bits (BitVec.ofFin (enc x) : BitVec b)
  get f:=dec (bitWord f).toFin
  exact x:=by rw [bitWord_bits,BitVec.toFin_ofFin,inv]

def codeMode : Mode→Fin 8 | .scan=>0 | .pair false=>1 | .pair true=>2 | .forward false=>3 | .forward true=>4 | .back=>5 | .done=>6
def readMode (p : Fin 8) : Mode := match p.val with | 0=>.scan | 1=>.pair false | 2=>.pair true | 3=>.forward false | 4=>.forward true | 5=>.back | _=>.done
def modeAlpha : Streaming.Alphabet Mode 3 := number codeMode readMode (by
  intro x;cases x with | scan|back|done=>rfl | pair b|forward b=>cases b <;> rfl)

def codeToken : Option Token→Fin 8
  | none=>0 | some (.single false)=>1 | some (.single true)=>2 | some (.pair false)=>3 | some (.pair true)=>4 | some (.word false)=>5 | some (.word true)=>6
def readToken (p : Fin 8) : Option Token := match p.val with
  | 1=>some (.single false) | 2=>some (.single true) | 3=>some (.pair false) | 4=>some (.pair true) | 5=>some (.word false) | 6=>some (.word true) | _=>none
def tokenAlpha : Streaming.Alphabet (Option Token) 3 := number codeToken readToken (by
  intro x;cases x with | none=>rfl | some t=>cases t with | single b|pair b|word b=>cases b <;> rfl)

def codeTag : Tag→Fin 8 | .stop=>0 | .bit false=>1 | .bit true=>2 | .bag=>3 | .literal=>4 | .polarity=>5
def outputs (x : Tag) := bits (BitVec.ofFin (codeTag x) : BitVec 3)

def widthAlpha : Streaming.Alphabet (Option Bool) 3 where
  put t:=![t.isSome,t.getD false,false]
  get f:=PublicTree.cellOf (f 0) (f 1)
  exact t:=by cases t with | none=>rfl | some b=>rfl

def symbol (b : Bool) := if b then Tag.literal else .bag
def optSign (b : Bool) : Option Tag := if b then some .polarity else none

def action : Mode→Option Token→Option Bool→Streaming.Rule Mode Tag
  | .scan,some (.single b),_=>⟨.scan,2,1,some (.bit b)⟩
  | .scan,some (.pair b),_=>⟨.pair b,2,1,some (.bit true)⟩
  | .scan,some (.word b),_=>⟨.forward b,2,2,some (.bit true)⟩
  | .scan,none,_=>⟨.done,1,1,some .stop⟩
  | .pair b,_,_=>⟨.scan,1,1,some (.bit b)⟩
  | .forward b,_,some true=>⟨.forward b,1,2,some (symbol b)⟩
  | .forward b,_,_=>⟨.back,1,0,optSign b⟩
  | .back,_,some true=>⟨.back,1,0,none⟩
  | .back,_,_=>⟨.scan,1,1,none⟩
  | .done,_,_=>⟨.done,1,1,none⟩

def expansion : Streaming.Schema Mode (Option Token) (Option Bool) Tag 3 3 :=
  ⟨modeAlpha,tokenAlpha,widthAlpha,outputs,.stop,action⟩

theorem width_pass (f : ℤ→Option Token) (a : ℕ) (b : Bool) (p : ℤ) (ys : List Tag) :
    Streaming.Runs expansion f (unary a) ⟨.forward b,p,1,ys⟩ (2*a+2) ⟨.scan,p,0,ys++payload a b⟩ := by
  let block:=ys++List.replicate a (symbol b)
  let full:=block++(optSign b).toList
  have up (j : Fin a) : unary a (1+(j.val:ℤ)*displacement 2)=some true := by
    have pos : ¬(1+(j.val:ℤ)≤0):=by omega
    have inside : 1+(j.val:ℤ)≤a:=by omega
    simp [unary,displacement,pos,inside]
  have down (j : Fin a) : unary a ((a:ℤ)+(j.val:ℤ)*displacement 0)=some true := by
    have pos : ¬((a:ℤ)-j.val≤0):=by omega
    have inside : (a:ℤ)-j.val≤a:=by omega
    simp [unary,displacement,sub_eq_add_neg] at pos inside ⊢
  have A : Streaming.Runs expansion f (unary a) ⟨.forward b,p,1,ys⟩ a ⟨.forward b,p,1+a,block⟩ := by
    simpa [displacement,Streaming.repeat_some,block] using
      Streaming.sweep expansion f (unary a) (.forward b) 2 (some (symbol b)) (some true) p rfl a 1 ys up
  have boundary : unary a (1+a)=some false:=by simp [unary];omega
  have B : Streaming.Runs expansion f (unary a) ⟨.forward b,p,1+a,block⟩ 1 ⟨.back,p,a,full⟩ := by
    have eq : (1:ℤ)+a+-1=a:=by omega
    simpa [expansion,Streaming.next,action,boundary,eq,displacement,full] using Streaming.single expansion f (unary a) ⟨.forward b,p,1+a,block⟩
  have C : Streaming.Runs expansion f (unary a) ⟨.back,p,a,full⟩ a ⟨.back,p,0,full⟩ := by
    simpa [displacement,Streaming.repeat_none] using
      Streaming.sweep expansion f (unary a) .back 0 none (some true) p rfl a a full down
  have D : Streaming.Runs expansion f (unary a) ⟨.back,p,0,full⟩ 1 ⟨.scan,p,0,full⟩ := by
    simpa [expansion,Streaming.next,action,unary,displacement] using Streaming.single expansion f (unary a) ⟨.back,p,0,full⟩
  have time : a+1+a+1=2*a+2:=by omega
  have out : full=ys++payload a b:=by cases b <;> simp [full,block,symbol,optSign,payload,List.append_assoc]
  simpa only [time,out] using (((A.chain expansion B).chain expansion C).chain expansion D)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.width_pass
