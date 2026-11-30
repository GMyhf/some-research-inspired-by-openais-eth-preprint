import Paper7.FinitePrecisionGateStream
import Paper7.CNFRenumber

/-! A standalone, declared-variable file from a typed shared DAG.
The two public counts declare all original input and gate variables,
including unused inputs, before the signed clause stream begins. -/

namespace Paper7.IndexedCNF

open BitStream GateStream SharedCircuit DefinitionalCNF
variable {I:Type} {G:ℕ→Type} {m n:ℕ}

abbrev Instance := (m:ℕ)×(n:ℕ)×CNF (Fin m⊕Fin n)

def file : Codec Instance := header.sigma (fun m=>header.sigma (fun n=>BitStream.formula ((address m).either (address n))))

def gateNames (e:I≃Fin m) (n:ℕ) : (I⊕Fin n)≃(Fin m⊕Fin n) := e.sumCongr (Equiv.refl _)

def data (e:I≃Fin m) (n:ℕ) (F:CNF (I⊕Fin n)) : Instance := ⟨m,n,rename (gateNames e n) F⟩

def raw {n:ℕ} (a:Codec I) (rows:∀{k},G k→CNF (I⊕Fin (k+1))) (p:Program G n) (o:Fin n) : Run :=
  let t:=chunks (a.either (address n)).put [[(.inr o,true)]] [false]
  go a (addressWidth n) rows p (low (addressWidth n) 0 []) t

def produce (e:I≃Fin m) (rows:∀{k},G k→CNF (I⊕Fin (k+1))) (p:Program G n) (o:Fin n) : Tape :=
  header.put m (header.put n (raw ((address m).via e) rows p o).tape)

theorem raw_bits (a:Codec I) (rows:∀{k},G k→CNF (I⊕Fin (k+1))) (p:Program G n) (o:Fin n) :
    (raw a rows p o).tape=chunks (a.either (address n)).put (whole rows p++[[(.inr o,true)]]) [false] := by
  unfold raw
  rw [generated a rows p 0 (by omega)]
  have idMap : place (I:=I) (n:=n) 0 (show 0+n≤n by omega)=id:=by
    funext v;rcases v with i|j
    · rfl
    · apply congrArg Sum.inr; apply Fin.ext; exact Nat.zero_add _
  rw [idMap,chunks_app]
  have idRows (L:CNF (I⊕Fin n)) : rename id L=L:=by simp [rename]
  rw [idRows]

theorem produced (e:I≃Fin m) (rows:∀{k},G k→CNF (I⊕Fin (k+1))) (p:Program G n) (o:Fin n) :
    produce e rows p o=file.bits (data e n (whole rows p++[[(.inr o,true)]])) := by
  let names:=(address m).either (address n)
  have rename_names : names.put ∘ gateNames e n=(((address m).via e).either (address n)).put:=by
    funext v t;cases v <;> rfl
  change header.put m (header.put n (raw _ _ _ _).tape)=header.put m (header.put n ((BitStream.formula names).put _ []))
  rw [raw_bits,←chunks_end]
  dsimp only [data]
  rw [chunks_map,rename_names]

def bound (m n q:ℕ) := 2*addressWidth (m+1)+2*addressWidth (n+1)+3+
  (3*(max (addressWidth m) (addressWidth n)+1)+8)*q

theorem data_bound (e:I≃Fin m) (F:CNF (I⊕Fin n)) (h:∀c∈F,c.length≤3) :
    file.size (data e n F)≤bound m n F.length := by
  let names:=(address m).either (address n)
  let w:=max (addressWidth m) (addressWidth n)+1
  have hw (v:Fin m⊕Fin n):names.size v≤w:=by
    rcases v with i|j
    · exact Nat.add_le_add_right (le_max_left ..) 1
    · exact Nat.add_le_add_right (le_max_right ..) 1
  have hren : ∀c∈rename (gateNames e n) F,c.length≤3 := by
    intro c hc
    obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hc
    simpa using h d hd
  have hc:=width_three names (rename (gateNames e n) F) w hw hren
  rw [CNFRenumber.clauses] at hc
  change 2*addressWidth (m+1)+1+(2*addressWidth (n+1)+1+(BitStream.formula names).size _ )≤_
  change _≤2*addressWidth (m+1)+2*addressWidth (n+1)+3+(3*w+8)*F.length
  dsimp only [data]
  omega

theorem bound_mono {m M n N q Q:ℕ} (hm:m≤M) (hn:n≤N) (hq:q≤Q) : bound m n q≤bound M N Q := by
  unfold bound
  gcongr <;> apply width_mono <;> omega

theorem nand_whole (p:Program (BoolGate I) n) : whole (@DefinitionalCNF.gateClauses I) p=DefinitionalCNF.encode p := by
  induction p with
  | empty=>rfl
  | push p g ih=>change rename liftVar _++_=rename liftVar _++_;rw [ih]

theorem truth_whole (p:Program (TruthCNF.Gate I) n) : whole (@TruthCNF.gateClauses I) p=TruthCNF.encode p := by
  induction p with
  | empty=>rfl
  | push p g ih=>change rename liftVar _++_=rename liftVar _++_;rw [ih]

theorem nand_file (e:I≃Fin m) (p:Program (BoolGate I) n) (o:Fin n) :
    let result:=produce e (@DefinitionalCNF.gateClauses I) p o
    file.parse result=some (data e n (withOutput p o),[]) ∧ result.length≤bound m n (3*n+1) := by
  dsimp only
  rw [produced,nand_whole]
  refine ⟨file.parse_bits _,(file.bit_length _).le.trans ?_⟩
  have hs:=output_size p o
  exact (data_bound e _ hs.2).trans (bound_mono le_rfl le_rfl hs.1)

theorem truth_file (e:I≃Fin m) (p:Program (TruthCNF.Gate I) n) (o:Fin n) :
    let result:=produce e (@TruthCNF.gateClauses I) p o
    file.parse result=some (data e n (TruthCNF.withOutput p o),[]) ∧ result.length≤bound m n (4*n+1) := by
  dsimp only
  rw [produced,truth_whole]
  refine ⟨file.parse_bits _,(file.bit_length _).le.trans ?_⟩
  have hs:=TruthCNF.output_size p o
  exact (data_bound e _ hs.2).trans (bound_mono le_rfl le_rfl hs.1)

#print axioms nand_file
#print axioms truth_file

end Paper7.IndexedCNF
