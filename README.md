# Teorema #1565 de MILO — Cierre de $d \equiv 2 \pmod 3$, Dicotomía $D \bmod 3$ y Saltos Óptimos $d \ge 13$ y $d \ge 73$ en Soporte Compuesto ($c = 2$, $N_3$)

**Identificador Lean 4:** `cierre_hipotenusa_no_cuadrada_d_2mod3_y_salto_d13_d73_soporte_compuesto_c2_8_164`  
**Origen:** `FORMAL_N3/HipotenusaNoCuadrada_SoporteCompuesto_8_164.lean` (líneas 78–202, Sección 8.164)  
**Autor:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia (`https://cuadradosmagicos3x3.com/`)  
**Fecha:** 18 de diciembre de 2026

---

## Español

### Enunciado principal
En el análisis de centros triprimos $N_3$ para el problema $9/9$ estrictamente positivo ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, ocho sumas mágicas iguales y primitividad), considérese un soporte compuesto impar $D = u v$ con $v = u + 2 \delta$, $u$ impar, $2 \mid \delta$, $H = (u + \delta)^2 + \delta^2 = d y^2$, $C = 2 \delta (u + \delta)$ y $\neg(3 \mid D)$. El **Teorema #1565 de MILO** demuestra incondicionalmente:
1. $H \equiv 1 \pmod 3$, $d \equiv 1 \pmod 3$ y **cierre total de $d \equiv 2 \pmod 3$** ($d = 5, 17, 29, 41, 53, 65, \dots$ para todo $y$);
2. $(3 \mid \delta \lor 3 \mid (u + \delta))$, $3 \mid C$ y $9 \mid C^2$;
3. **Dicotomía exacta módulo 3:** $D \equiv 1 \pmod 3 \iff 3 \mid \delta$, y $D \equiv 2 \pmod 3 \iff 3 \mid (u + \delta)$;
4. **Saltos óptimos módulo 24:**
   - si $\delta \equiv 2 \pmod 4$, entonces $d \equiv 13 \pmod{24}$ y $13 \le d$;
   - si $4 \mid \delta$, entonces $d \equiv 1 \pmod{24}$, y si además $1 < d$, $d \ne 25$ y $d \ne 49$, entonces $73 \le d$.

### Cinco motores estructurales certificados
1. **`identidades_enlace_soporte_compuesto_1565`**: identidades algebraicas exactas $D + \delta^2 = (u + \delta)^2$, $H = D + 2\delta^2$, $2H = u^2 + v^2$ y la terna pitagórica $D^2 + C^2 = H^2$.
2. **`dicotomia_exclusiva_mod3_y_coprimalidad_y_1565`**: exclusividad mutua $\neg(3 \mid \delta \land 3 \mid (u + \delta))$ y coprimalidad con $6$: $y \bmod 6 \in \{1, 5\}$ ($1 < y \implies 5 \le y$).
3. **`testigos_optimalidad_d13_y_d73_1565`**: testigos exactos de optimalidad para $d = 13$ ($(u, \delta, v, D, H, d, y, C) = (1, 2, 5, 5, 13, 13, 1, 12)$) y $d = 73$ ($(29, 12, 53, 1537, 1825, 73, 5, 984)$).
4. **`necesidad_hipotesis_1565`**: necesidad estricta de $\neg(3 \mid D)$ (testigo $(3, 2, 7, 21, 29, 29, 1, 20)$ con $d \equiv 2 \pmod 3$), de $d \ne 25$ ($(47, 16, 79, 3713, 4225, 25, 13, 2016)$) y de $d \ne 49$ ($(49, 56, 161, 7889, 14161, 49, 17, 11760)$).
5. **`teorema_1565_maestro`**: integración unificada de todos los motores.

### Alcance honesto
Este paquete cierra incondicionalmente $d \equiv 2 \pmod 3$ en soporte compuesto bajo $\neg(3 \mid D)$ junto con los saltos óptimos $d \ge 13$ y $d \ge 73$. Permanecen abiertos el cierre global de Nivel 3 ($N_3$), el problema $8/9$ positivo, un segundo $7/9$ distinto de `AB1` y el problema general $9/9$ estrictamente positivo ($\omega(E) \ge 4$).

---

## English

### Main Statement
Within the MILO investigation of the strictly positive $9/9$ magic square of squares problem ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$) at Level 3 ($N_3$), consider an odd composite support $D = u v$ with $v = u + 2\delta$, $u$ odd, $2 \mid \delta$, $H = (u + \delta)^2 + \delta^2 = d y^2$, $C = 2\delta(u + \delta)$, and $\neg(3 \mid D)$. **Theorem #1565 of MILO** unconditionally proves:
- $H \equiv 1 \pmod 3$, $d \equiv 1 \pmod 3$, and unconditional closure of all $d \equiv 2 \pmod 3$;
- exact mod-3 dichotomy $D \equiv 1 \pmod 3 \iff 3 \mid \delta$ and $D \equiv 2 \pmod 3 \iff 3 \mid (u + \delta)$, forcing $3 \mid C$ and $9 \mid C^2$;
- optimal lower bounds $d \equiv 13 \pmod{24}$ ($13 \le d$) when $\delta \equiv 2 \pmod 4$, and $d \equiv 1 \pmod{24}$ ($73 \le d$ for $1 < d$, $d \ne 25, 49$) when $4 \mid \delta$.

### Package Contents (12 canonical files)
- `Articulo_Cientifico_Teorema_1565.pdf` / `.tex`
- `Demostracion_Completa_Teorema_1565.pdf` / `.tex`
- `Teorema1565HipotenusaNoCuadrada.lean` (pure extract)
- `Teorema1565HipotenusaNoCuadradaVerificado.lean` (5 structural engines + master theorem)
- `README.md`, `VERIFICACION_FINAL_LEAN.txt`, `verificacion_lean_registro.txt`
- `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`
