import Paper7.AlgebraPermissionExposedBatchFile
import Paper7.AlgebraPermissionExposedSliceFile

/-! A bare list of Boolean presence/data pairs is a complete ordinary
file. The ordinary output retains exactly the data of its occupied
pairs, including the last occupied zero. -/
namespace Paper7.PermissionExposedPairFilter
open PermissionExposedPairStream PermissionExposedBatchWire NativeBinary
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Flat Interpreter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def size:Term 1:=.var 0
def addr:Term 2:=(Term.constant 2).times (.var (Fin.last 1))
def ports:FamilyFile.Selection 1:=⟨size,addr,addr.plus (.constant 1)⟩
def result (x:Input):=Fields.word (FamilyFile.original .empty ports x)
theorem sites_ (v:Fin 1→ℕ):ports.pairs v=sites 0 (v 0):=by
  unfold ports FamilyFile.Selection.pairs sites
  apply List.map_congr_left;intro j _
  have d:addr.eval (extend v j)=2*j:=by simp only [addr,Term.times_value,Term.eval,extend,Fin.lastCases_last]
  change (addr.eval (extend v j),addr.eval (extend v j)+1)=_;rw [d,Nat.zero_add]
theorem content (xs:List Pair_):Fields.bits (result (Fields.word (raw xs)))=selected xs:=by
  let L:=(raw xs).length;let ys:=full xs L;let m:=memory (raw xs)
  have room:xs.length≤L:=by change xs.length≤(raw xs).length;rw [raw_length];omega
  obtain ⟨l,expanded,selected_⟩:=all_ xs L room
  have seen:view m 0 (raw ys).length=raw ys:=by
    rw [expanded,PermissionExposedSentinel.pad_length,view_ofFn]
    apply congrArg List.ofFn;funext i
    have pos:¬(i.val:ℤ)<0:=by omega
    simp only [m,Nat.zero_add,NativeBinary.memory,Streaming.sym,if_neg pos,Int.toNat_natCast]
  have out:=PermissionExposedPairStream.printed m 0 ys seen
  rw [l] at out
  rw [result,Fields.bits_word,FamilyFile.original,Fields.bits_word,FamilyFile.result,sites_]
  exact out.trans selected_
theorem physical:∃D:Decider,∃o:Fin D.k,∃C e:ℕ,PrintsWithin D o result (fun z=>C*(z+1)^e):=by
  obtain ⟨C,e,run⟩:=FamilyFile.files (.empty:Family 1) ports
  exact ⟨FamilyFile.transducer .empty ports,FamilyFile.output .empty ports,C,e,run⟩

theorem compose_poly {D E:Decider} {o:Fin D.k} {i:Fin E.k} {f g:Input→Input} {a b c d:ℕ}
    (one:PrintsWithin D o f (fun n=>a*(n+1)^b)) (two:PrintsWithin E i g (fun n=>c*(n+1)^d)):
    ∃A e:ℕ,PrintsWithin (call D o E) (slot o i) (g∘f) (fun n=>A*(n+1)^e):=by
  let P:=fun n=>a*(n+1)^b;let R:=fun n=>c*(n+P n+1)^d
  have fit (x:Input):(f x).1≤x.1+P x.1:=Decoder.size (one x)
  have combine:=compose one two (W:=R) (fun x=>Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (fit x) 1) d))
  have cost:PolyBound (fun n=>P n+1+R n):=by
    unfold R P
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨A,e,upper⟩:=cost
  refine ⟨A,e,?_⟩;intro x;obtain ⟨t,ht,rest⟩:=combine x;exact ⟨t,ht.trans (upper x.1),rest⟩

theorem selected_file (F:Family k) (hk:k≤252) (a n:Term k):
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun z=>C*(z+1)^e) ∧
      ∀(v:Fin k→ℕ) (xs:List Bool) (ps:List Pair_),ps.length=n.eval v →
      view (rows 0 (memory xs) (F.rows v)) (a.eval v) (raw ps).length=raw ps →
      Fields.bits (f (RawFamily.binarySource hk v xs))=selected ps:=by
  obtain ⟨D,o,f,_,_,disk,read⟩:=PermissionExposedSliceFile.ordinary F hk a ((Term.constant 2).times n)
  obtain ⟨E,i,_,_,filter⟩:=physical
  obtain ⟨C,e,clock⟩:=compose_poly disk filter
  refine ⟨_,_,_,C,e,clock,?_⟩
  intro v xs ps size_ placed
  have r:=read v xs
  rw [Term.times_value,show (Term.constant 2:Term k).eval v=2 from rfl,←size_,←raw_length] at r
  have init:f (RawFamily.binarySource hk v xs)=Fields.word (raw ps):=by
    rw [←r.trans placed,Fields.word_bits]
  change Fields.bits (result (f _))=_
  rw [init];exact content ps
#print axioms selected_file
end Paper7.PermissionExposedPairFilter
