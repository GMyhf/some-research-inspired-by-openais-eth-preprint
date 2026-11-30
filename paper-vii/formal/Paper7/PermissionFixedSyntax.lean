import Paper7.PermissionFixedProgramMachine

/-! Validity of all declared gate records and of the final designated-output
field. A malformed unused row is rejected even if the final row has value one. -/
namespace Paper7.PermissionFixedSyntax
open SharedCircuit UniversalCodec UniversalSemantics PermissionFixedProgramBytes
abbrev Desc (s:ℕ):=Fin (s+1)→Fin (width s)→Bool
def Legal (d:Desc s):Prop:=∃(p:Program (BoolGate (Fin s)) s) (o:Fin s),∀i:Fin (s+1),d i=UniversalOutput.description p o i.val
def Row (d:Desc s) (i:Fin s):Prop:=∃g:Code s i.val,FiniteThreshold.number (d i.castSucc)=number g
def Output (d:Desc s):Prop:=∃o:Fin s,FiniteThreshold.number (d (Fin.last s))=o.val
theorem digits (d:Desc s) (i:Fin s) (g:Code s i.val):
    d i.castSucc=bits g ↔ FiniteThreshold.number (d i.castSucc)=number g:=by
  have law:=bits_number i.isLt.le g
  exact ⟨fun h=>(congrArg FiniteThreshold.number h).trans law,fun h=>FiniteThreshold.number_injective _ (h.trans law.symm)⟩
theorem install (d:Desc s) (k:ℕ) (inside:k≤s) (ok:∀i:Fin s,i.val<k→Row d i):
    ∃p:Program (BoolGate (Fin s)) k,∀i:Fin s,(h:i.val<k)→d i.castSucc=rows p i.val:=by
  induction k with
  | zero=>exact ⟨.empty,fun i h=>(Nat.not_lt_zero i.val h).elim⟩
  | succ k ih=>
    let j:Fin s:=⟨k,inside⟩;obtain ⟨g,hit⟩:=ok j (Nat.lt_succ_self k)
    obtain ⟨p,prev⟩:=ih (by omega) (fun i hi=>ok i (by omega))
    refine ⟨.push p (gate g),?_⟩;intro i hi;by_cases at_:i.val=k
    · have eq:i=j:=Fin.ext at_;subst i
      have admitted:ofGate (gate g)=g:=by rcases g with b|(x|⟨x,y⟩) <;>rfl
      rw [rows,if_pos rfl,admitted];exact (digits d j g).mpr hit
    · rw [rows,if_neg at_];exact prev i (by omega)
theorem row_of (p:Program (BoolGate (Fin s)) k) (i:ℕ) (hi:i<k):
    ∃g:Code s i,rows p i=bits g:=by
  induction p with
  | empty=>omega
  | @push k p g ih=>
    by_cases eq:i=k
    · subst i;exact ⟨ofGate g,by rw [rows,if_pos rfl]⟩
    · rw [rows,if_neg eq];exact ih (by omega)
theorem legal (d:Desc s):Legal d↔(∀i:Fin s,Row d i) ∧ Output d:=by
  constructor
  · rintro ⟨p,o,match_⟩;constructor
    · intro i;obtain ⟨g,record⟩:=row_of p i.val i.isLt
      have val:=match_ i.castSucc
      change d i.castSucc=(if i.val=s then _ else _) at val
      rw [if_neg (Nat.ne_of_lt i.isLt)] at val;change d i.castSucc=rows p i.val at val;rw [record] at val;exact ⟨g,(digits d i g).mp val⟩
    · refine ⟨o,?_⟩
      have val:=match_ (Fin.last s);change d (Fin.last s)=(if s=s then _ else _) at val
      rw [if_pos rfl] at val;rw [val,FiniteThreshold.number_digits _ _ (UniversalOutput.index_bound o)]
  · rintro ⟨valid,⟨o,out⟩⟩;obtain ⟨p,body⟩:=install d s le_rfl (fun i _=>valid i)
    refine ⟨p,o,?_⟩;intro i;by_cases done_:i.val=s
    · have eq:i=Fin.last s:=Fin.ext done_;subst i
      change d (Fin.last s)=(if s=s then _ else _);rw [if_pos rfl]
      apply FiniteThreshold.number_injective _;rw [FiniteThreshold.number_digits _ _ (UniversalOutput.index_bound o),out]
    · have lo:i.val<s:=by have:=i.isLt;omega
      let j:Fin s:=⟨i.val,lo⟩
      rw [UniversalOutput.description,if_neg done_];exact body j lo
#print axioms legal
end Paper7.PermissionFixedSyntax
